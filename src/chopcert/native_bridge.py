"""ctypes bridge to the compiled C++20/AVX-512F ChopCert native DLL."""

from __future__ import annotations

import ctypes
import os
from dataclasses import dataclass
from pathlib import Path

from chopcert.ir import TriggerRule, TxPiece


def _default_dll_path() -> Path:
    env_override = os.environ.get("CHOPCERT_DLL_PATH")
    if env_override:
        return Path(env_override)
    repo_root = Path(__file__).resolve().parents[2]
    return repo_root / "artifacts" / "build" / "chopcert_avx512.dll"


@dataclass(frozen=True)
class NativeTriggerExpansionResult:
    read_masks: list[int]
    write_masks: list[int]
    may_abort: list[bool]
    trigger_ranks: list[int]
    dag_acyclic: bool


@dataclass(frozen=True)
class NativeRollbackMoversResult:
    rollback_safe: bool
    first_abort_violation: int
    pair_disjoint: list[bool]
    all_pairs_disjoint: bool


class ChopCertNative:
    """Thin fail-closed ctypes wrapper around `chopcert_avx512.dll`."""

    def __init__(self, dll_path: Path | str | None = None) -> None:
        path = Path(dll_path) if dll_path is not None else _default_dll_path()
        if not path.is_file():
            raise FileNotFoundError(f"ChopCert native DLL not found at {path}")
        self.dll_path = path.resolve()
        self._lib = ctypes.CDLL(str(self.dll_path))
        self._bind()

    def _bind(self) -> None:
        u64p = ctypes.POINTER(ctypes.c_uint64)
        u32p = ctypes.POINTER(ctypes.c_uint32)
        u8p = ctypes.POINTER(ctypes.c_uint8)
        i32p = ctypes.POINTER(ctypes.c_int32)

        self._lib.cc_abi_version.argtypes = []
        self._lib.cc_abi_version.restype = ctypes.c_int32

        self._lib.cc_has_avx512f.argtypes = []
        self._lib.cc_has_avx512f.restype = ctypes.c_int32

        self._lib.cc_expand_triggers_dag_avx512.argtypes = [
            ctypes.c_int32,
            u64p,
            u64p,
            u8p,
            ctypes.c_int32,
            u32p,
            u64p,
            u64p,
            u8p,
            u64p,
            u64p,
            u8p,
            i32p,
            i32p,
        ]
        self._lib.cc_expand_triggers_dag_avx512.restype = ctypes.c_int32

        self._lib.cc_detect_sc_cycle_avx512.argtypes = [
            ctypes.c_int32,
            u32p,
            u32p,
            u64p,
            u64p,
            i32p,
            ctypes.c_int32,
            i32p,
        ]
        self._lib.cc_detect_sc_cycle_avx512.restype = ctypes.c_int32

        self._lib.cc_verify_rollback_and_movers_avx512.argtypes = [
            ctypes.c_int32,
            u32p,
            u8p,
            ctypes.c_int32,
            u64p,
            u64p,
            u64p,
            u64p,
            u8p,
            i32p,
            i32p,
            i32p,
        ]
        self._lib.cc_verify_rollback_and_movers_avx512.restype = ctypes.c_int32

        self._lib.cc_sha256_canonical.argtypes = [
            ctypes.c_char_p,
            ctypes.c_size_t,
            ctypes.c_char_p,
        ]
        self._lib.cc_sha256_canonical.restype = ctypes.c_int32

    @property
    def abi_version(self) -> int:
        return int(self._lib.cc_abi_version())

    @property
    def has_avx512f(self) -> bool:
        return int(self._lib.cc_has_avx512f()) == 1

    def expand_triggers_dag(
        self,
        pieces: list[TxPiece],
        triggers: list[TriggerRule],
    ) -> NativeTriggerExpansionResult:
        n_p = len(pieces)
        n_t = len(triggers)

        p_r = (ctypes.c_uint64 * max(n_p, 1))(*(p.read_mask for p in pieces))
        p_w = (ctypes.c_uint64 * max(n_p, 1))(*(p.write_mask for p in pieces))
        p_a = (ctypes.c_uint8 * max(n_p, 1))(*(1 if p.may_abort else 0 for p in pieces))

        t_src = (ctypes.c_uint32 * max(n_t, 1))(*(t.src_table for t in triggers))
        t_r = (ctypes.c_uint64 * max(n_t, 1))(*(t.read_mask for t in triggers))
        t_w = (ctypes.c_uint64 * max(n_t, 1))(*(t.write_mask for t in triggers))
        t_a = (ctypes.c_uint8 * max(n_t, 1))(*(1 if t.may_abort else 0 for t in triggers))

        out_r = (ctypes.c_uint64 * max(n_p, 1))()
        out_w = (ctypes.c_uint64 * max(n_p, 1))()
        out_a = (ctypes.c_uint8 * max(n_p, 1))()
        out_ranks = (ctypes.c_int32 * max(n_t, 1))()
        out_dag = ctypes.c_int32(0)

        rc = int(
            self._lib.cc_expand_triggers_dag_avx512(
                n_p,
                p_r,
                p_w,
                p_a,
                n_t,
                t_src,
                t_r,
                t_w,
                t_a,
                out_r,
                out_w,
                out_a,
                out_ranks,
                ctypes.byref(out_dag),
            )
        )
        if rc != 0:
            raise RuntimeError(f"cc_expand_triggers_dag_avx512 failed with rc={rc}")

        return NativeTriggerExpansionResult(
            read_masks=[int(out_r[i]) for i in range(n_p)],
            write_masks=[int(out_w[i]) for i in range(n_p)],
            may_abort=[bool(out_a[i]) for i in range(n_p)],
            trigger_ranks=[int(out_ranks[i]) for i in range(n_t)],
            dag_acyclic=(int(out_dag.value) == 1),
        )

    def detect_sc_cycle(
        self,
        piece_ids: list[int],
        tx_ids: list[int],
        read_masks: list[int],
        write_masks: list[int],
        witness_cap: int = 64,
    ) -> tuple[bool, list[int]]:
        n_p = len(piece_ids)
        if not (len(tx_ids) == len(read_masks) == len(write_masks) == n_p):
            raise ValueError("Mismatched array lengths for detect_sc_cycle")
        if n_p <= 1:
            return False, []

        arr_pid = (ctypes.c_uint32 * n_p)(*piece_ids)
        arr_tx = (ctypes.c_uint32 * n_p)(*tx_ids)
        arr_r = (ctypes.c_uint64 * n_p)(*read_masks)
        arr_w = (ctypes.c_uint64 * n_p)(*write_masks)
        wit = (ctypes.c_int32 * max(witness_cap, 2))()
        wit_len = ctypes.c_int32(0)

        rc = int(
            self._lib.cc_detect_sc_cycle_avx512(
                n_p,
                arr_pid,
                arr_tx,
                arr_r,
                arr_w,
                wit,
                max(witness_cap, 2),
                ctypes.byref(wit_len),
            )
        )
        if rc < 0:
            raise RuntimeError(f"cc_detect_sc_cycle_avx512 failed with rc={rc}")
        return (rc == 1), [int(wit[i]) for i in range(int(wit_len.value))]

    def verify_rollback_and_movers(
        self,
        piece_indices: list[int],
        piece_may_abort: list[bool],
        mover_pairs: list[tuple[int, int, int, int]],
    ) -> NativeRollbackMoversResult:
        n_p = len(piece_indices)
        if len(piece_may_abort) != n_p:
            raise ValueError("Mismatched piece_indices and piece_may_abort lengths")
        n_pairs = len(mover_pairs)

        arr_pidx = (ctypes.c_uint32 * max(n_p, 1))(*piece_indices)
        arr_abort = (ctypes.c_uint8 * max(n_p, 1))(*(1 if a else 0 for a in piece_may_abort))

        a_r = (ctypes.c_uint64 * max(n_pairs, 1))(*(p[0] for p in mover_pairs))
        a_w = (ctypes.c_uint64 * max(n_pairs, 1))(*(p[1] for p in mover_pairs))
        b_r = (ctypes.c_uint64 * max(n_pairs, 1))(*(p[2] for p in mover_pairs))
        b_w = (ctypes.c_uint64 * max(n_pairs, 1))(*(p[3] for p in mover_pairs))
        out_disj = (ctypes.c_uint8 * max(n_pairs, 1))()

        out_rb = ctypes.c_int32(0)
        out_viol = ctypes.c_int32(-1)
        out_all_disj = ctypes.c_int32(0)

        rc = int(
            self._lib.cc_verify_rollback_and_movers_avx512(
                n_p,
                arr_pidx,
                arr_abort,
                n_pairs,
                a_r,
                a_w,
                b_r,
                b_w,
                out_disj,
                ctypes.byref(out_rb),
                ctypes.byref(out_viol),
                ctypes.byref(out_all_disj),
            )
        )
        if rc != 0:
            raise RuntimeError(f"cc_verify_rollback_and_movers_avx512 failed with rc={rc}")

        return NativeRollbackMoversResult(
            rollback_safe=(int(out_rb.value) == 1),
            first_abort_violation=int(out_viol.value),
            pair_disjoint=[bool(out_disj[i]) for i in range(n_pairs)],
            all_pairs_disjoint=(int(out_all_disj.value) == 1),
        )

    def sha256_canonical(self, data: bytes) -> str:
        buf = ctypes.create_string_buffer(65)
        rc = int(self._lib.cc_sha256_canonical(data, len(data), buf))
        if rc != 0:
            raise RuntimeError(f"cc_sha256_canonical failed with rc={rc}")
        return buf.value.decode("ascii")


_CACHED_NATIVE: ChopCertNative | None = None


def get_native(dll_path: Path | str | None = None) -> ChopCertNative:
    """Return a cached native DLL handle (or load an explicit path)."""
    global _CACHED_NATIVE
    if dll_path is not None:
        return ChopCertNative(dll_path)
    if _CACHED_NATIVE is None:
        _CACHED_NATIVE = ChopCertNative()
    return _CACHED_NATIVE
