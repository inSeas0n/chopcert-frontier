#pragma once

#include <stddef.h>
#include <stdint.h>

#ifdef _WIN32
#  ifdef CHOPCERT_BUILD_DLL
#    define CHOPCERT_API __declspec(dllexport)
#  else
#    define CHOPCERT_API __declspec(dllimport)
#  endif
#else
#  define CHOPCERT_API __attribute__((visibility("default")))
#endif

#ifdef __cplusplus
extern "C" {
#endif

/* Returns ABI version integer (100 = v1.0.0). */
CHOPCERT_API int32_t cc_abi_version(void);

/* Returns 1 if CPU reports AVX-512F support via CPUID, else 0. */
CHOPCERT_API int32_t cc_has_avx512f(void);

/*
 * Vectorized 64-bit bitset trigger-footprint transitive closure & strict
 * topological rank verifier (CH3).
 *
 * - Runs `n_triggers` AVX-512F closure rounds across all pieces (matching Lean
 *   `expandPieceFuel triggers.length` bit-for-bit even if the trigger graph is
 *   cyclic).
 * - Computes trigger cascade graph edges (u -> v iff u.write_mask has bit
 *   v.src_table) and verifies strict Nat rank (rank[u] > rank[v]) via Kahn's
 *   algorithm.
 * - Sets `*out_dag_acyclic = 1` and fills `out_trig_ranks[0..n_triggers-1]`
 *   (>= 0) iff acyclic; sets `*out_dag_acyclic = 0` and fills `-1` on cyclic
 *   triggers (including self-loops).
 *
 * Returns 0 on success, negative error code on invalid arguments.
 */
CHOPCERT_API int32_t cc_expand_triggers_dag_avx512(
    int32_t n_pieces,
    const uint64_t* piece_read_masks,
    const uint64_t* piece_write_masks,
    const uint8_t* piece_may_abort,
    int32_t n_triggers,
    const uint32_t* trig_src_tables,
    const uint64_t* trig_read_masks,
    const uint64_t* trig_write_masks,
    const uint8_t* trig_may_abort,
    uint64_t* out_read_masks,
    uint64_t* out_write_masks,
    uint8_t* out_may_abort,
    int32_t* out_trig_ranks,
    int32_t* out_dag_acyclic);

/*
 * AVX-512F bitmatrix SC-cycle detector over G_T = C U (S \ S(T)) (CH1).
 *
 * Exact equivalence to Lean `ChopCert.HasSCCycle`:
 * Returns 1 if there exists a transaction T and distinct pieces u, v in T such
 * that v is reachable from u in G_T; returns 0 if SC-acyclic; returns < 0 on
 * invalid input.
 *
 * If `out_witness_ids` != NULL and `witness_cap` >= 2 and a cycle is found,
 * writes the witness piece IDs `[u.id, ..., v.id]` and sets `*out_witness_len`.
 */
CHOPCERT_API int32_t cc_detect_sc_cycle_avx512(
    int32_t n_pieces,
    const uint32_t* piece_ids,
    const uint32_t* tx_ids,
    const uint64_t* read_masks,
    const uint64_t* write_masks,
    int32_t* out_witness_ids,
    int32_t witness_cap,
    int32_t* out_witness_len);

/*
 * Vectorized batch Rollback-First-Piece (CH2) & disjoint-footprint Lipton
 * mover conflict-mask checker (CH5).
 *
 * - Rollback check: sets `*out_rollback_safe = 1` iff for every piece i,
 *   `piece_may_abort[i] != 0 => piece_idx[i] == 0`. Also stores the first
 *   violating piece index in `*out_first_abort_violation` (or -1 if safe).
 * - Mover pairs check: for each pair k in [0, n_pairs), evaluates whether
 *   footprints `(a_read[k], a_write[k])` and `(b_read[k], b_write[k])` are
 *   disjoint (`(wA & (wB | rB)) == 0 && (wB & rA) == 0`), writing 1 or 0 to
 *   `out_pair_disjoint[k]`. Sets `*out_all_pairs_disjoint = 1` iff all pairs
 *   are disjoint.
 *
 * Returns 0 on success, negative on invalid arguments.
 */
CHOPCERT_API int32_t cc_verify_rollback_and_movers_avx512(
    int32_t n_pieces,
    const uint32_t* piece_idx,
    const uint8_t* piece_may_abort,
    int32_t n_pairs,
    const uint64_t* pair_a_read,
    const uint64_t* pair_a_write,
    const uint64_t* pair_b_read,
    const uint64_t* pair_b_write,
    uint8_t* out_pair_disjoint,
    int32_t* out_rollback_safe,
    int32_t* out_first_abort_violation,
    int32_t* out_all_pairs_disjoint);

/*
 * Deterministic zero-dependency FIPS 180-4 SHA-256 digest.
 * Writes 64 lowercase hex characters + NUL terminator into `out_hex_65`
 * (must be at least 65 bytes). Returns 0 on success, negative on error.
 */
CHOPCERT_API int32_t cc_sha256_canonical(
    const uint8_t* data,
    size_t len,
    char* out_hex_65);

#ifdef __cplusplus
}
#endif
