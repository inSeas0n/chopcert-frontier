#define CHOPCERT_BUILD_DLL
#include "chopcert_avx512.h"

#if defined(__AVX512F__)
#  include <immintrin.h>
#endif
#ifdef _MSC_VER
#  include <intrin.h>
#endif

#include <algorithm>
#include <cstdlib>
#include <cstring>
#include <unordered_map>
#include <vector>

namespace {

constexpr int32_t kAbiVersion = 100;

inline uint64_t* alloc_aligned_u64(size_t count) {
    if (count == 0) return nullptr;
#ifdef _MSC_VER
    return static_cast<uint64_t*>(_aligned_malloc(count * sizeof(uint64_t), 64));
#else
    void* ptr = nullptr;
    if (posix_memalign(&ptr, 64, count * sizeof(uint64_t)) != 0) return nullptr;
    return static_cast<uint64_t*>(ptr);
#endif
}

inline void free_aligned_u64(uint64_t* ptr) {
    if (!ptr) return;
#ifdef _MSC_VER
    _aligned_free(ptr);
#else
    free(ptr);
#endif
}

struct AlignedU64Buf {
    uint64_t* data = nullptr;
    size_t size = 0;

    AlignedU64Buf() = default;
    explicit AlignedU64Buf(size_t n) : data(alloc_aligned_u64(n)), size(n) {
        if (data && n > 0) std::memset(data, 0, n * sizeof(uint64_t));
    }
    ~AlignedU64Buf() { free_aligned_u64(data); }

    AlignedU64Buf(const AlignedU64Buf&) = delete;
    AlignedU64Buf& operator=(const AlignedU64Buf&) = delete;
};

inline uint32_t ctz64(uint64_t x) {
#ifdef _MSC_VER
    unsigned long idx = 0;
    _BitScanForward64(&idx, x);
    return static_cast<uint32_t>(idx);
#else
    return static_cast<uint32_t>(__builtin_ctzll(x));
#endif
}

inline uint32_t rotr32(uint32_t x, uint32_t n) {
    return (x >> n) | (x << (32u - n));
}

constexpr uint32_t kSha256K[64] = {
    0x428a2f98u, 0x71374491u, 0xb5c0fbcfu, 0xe9b5dba5u,
    0x3956c25bu, 0x59f111f1u, 0x923f82a4u, 0xab1c5ed5u,
    0xd807aa98u, 0x12835b01u, 0x243185beu, 0x550c7dc3u,
    0x72be5d74u, 0x80deb1feu, 0x9bdc06a7u, 0xc19bf174u,
    0xe49b69c1u, 0xefbe4786u, 0x0fc19dc6u, 0x240ca1ccu,
    0x2de92c6fu, 0x4a7484aau, 0x5cb0a9dcu, 0x76f988dau,
    0x983e5152u, 0xa831c66du, 0xb00327c8u, 0xbf597fc7u,
    0xc6e00bf3u, 0xd5a79147u, 0x06ca6351u, 0x14292967u,
    0x27b70a85u, 0x2e1b2138u, 0x4d2c6dfcu, 0x53380d13u,
    0x650a7354u, 0x766a0abbu, 0x81c2c92eu, 0x92722c85u,
    0xa2bfe8a1u, 0xa81a664bu, 0xc24b8b70u, 0xc76c51a3u,
    0xd192e819u, 0xd6990624u, 0xf40e3585u, 0x106aa070u,
    0x19a4c116u, 0x1e376c08u, 0x2748774cu, 0x34b0bcb5u,
    0x391c0cb3u, 0x4ed8aa4au, 0x5b9cca4fu, 0x682e6ff3u,
    0x748f82eeu, 0x78a5636fu, 0x84c87814u, 0x8cc70208u,
    0x90befffau, 0xa4506cebu, 0xbef9a3f7u, 0xc67178f2u
};

inline void sha256_compress(uint32_t state[8], const uint8_t block[64]) {
    uint32_t w[64];
    for (int i = 0; i < 16; ++i) {
        w[i] = (static_cast<uint32_t>(block[i * 4 + 0]) << 24) |
               (static_cast<uint32_t>(block[i * 4 + 1]) << 16) |
               (static_cast<uint32_t>(block[i * 4 + 2]) << 8) |
               (static_cast<uint32_t>(block[i * 4 + 3]));
    }
    for (int i = 16; i < 64; ++i) {
        uint32_t s0 = rotr32(w[i - 15], 7) ^ rotr32(w[i - 15], 18) ^ (w[i - 15] >> 3);
        uint32_t s1 = rotr32(w[i - 2], 17) ^ rotr32(w[i - 2], 19) ^ (w[i - 2] >> 10);
        w[i] = w[i - 16] + s0 + w[i - 7] + s1;
    }
    uint32_t a = state[0], b = state[1], c = state[2], d = state[3];
    uint32_t e = state[4], f = state[5], g = state[6], h = state[7];
    for (int i = 0; i < 64; ++i) {
        uint32_t s1 = rotr32(e, 6) ^ rotr32(e, 11) ^ rotr32(e, 25);
        uint32_t ch = (e & f) ^ ((~e) & g);
        uint32_t t1 = h + s1 + ch + kSha256K[i] + w[i];
        uint32_t s0 = rotr32(a, 2) ^ rotr32(a, 13) ^ rotr32(a, 22);
        uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
        uint32_t t2 = s0 + maj;
        h = g;
        g = f;
        f = e;
        e = d + t1;
        d = c;
        c = b;
        b = a;
        a = t1 + t2;
    }
    state[0] += a; state[1] += b; state[2] += c; state[3] += d;
    state[4] += e; state[5] += f; state[6] += g; state[7] += h;
}

}  // namespace

extern "C" {

CHOPCERT_API int32_t cc_abi_version(void) {
    return kAbiVersion;
}

CHOPCERT_API int32_t cc_has_avx512f(void) {
#if !defined(__AVX512F__)
    return 0;
#elif defined(_MSC_VER)
    int info[4] = {0, 0, 0, 0};
    __cpuidex(info, 7, 0);
    return (info[1] & (1 << 16)) ? 1 : 0;
#else
    return __builtin_cpu_supports("avx512f") ? 1 : 0;
#endif
}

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
    int32_t* out_dag_acyclic) {
    if (n_pieces < 0 || n_triggers < 0 || !out_dag_acyclic) {
        return -1;
    }
    if (n_pieces > 0 && (!piece_read_masks || !piece_write_masks || !piece_may_abort ||
                         !out_read_masks || !out_write_masks || !out_may_abort)) {
        return -2;
    }
    if (n_triggers > 0 && (!trig_src_tables || !trig_read_masks || !trig_write_masks ||
                           !trig_may_abort || !out_trig_ranks)) {
        return -3;
    }

    // 1. Copy initial piece footprints.
    for (int32_t i = 0; i < n_pieces; ++i) {
        out_read_masks[i] = piece_read_masks[i];
        out_write_masks[i] = piece_write_masks[i];
        out_may_abort[i] = piece_may_abort[i] ? 1u : 0u;
    }

    // 2. Verify trigger-cascade DAG & compute strict Nat rank (rank[u] > rank[v]
    //    for every firing edge u -> v where u.write_mask contains v.src_table).
    //    Uses reverse Kahn peeling: sinks get rank 0, predecessors get 1 + max child rank.
    if (n_triggers == 0) {
        *out_dag_acyclic = 1;
        return 0;
    }

    std::vector<uint64_t> src_bit(static_cast<size_t>(n_triggers), 0ULL);
    for (int32_t t = 0; t < n_triggers; ++t) {
        if (trig_src_tables[t] >= 64u) {
            *out_dag_acyclic = 0;
            return -4;
        }
        src_bit[static_cast<size_t>(t)] = (1ULL << trig_src_tables[t]);
        out_trig_ranks[t] = -1;
    }

    std::vector<std::vector<int32_t>> out_adj(static_cast<size_t>(n_triggers));
    std::vector<std::vector<int32_t>> in_adj(static_cast<size_t>(n_triggers));
    std::vector<int32_t> out_deg(static_cast<size_t>(n_triggers), 0);
    bool has_self_loop = false;

    for (int32_t u = 0; u < n_triggers; ++u) {
        uint64_t uw = trig_write_masks[u];
        for (int32_t v = 0; v < n_triggers; ++v) {
            if ((uw & src_bit[static_cast<size_t>(v)]) != 0ULL) {
                if (u == v) has_self_loop = true;
                out_adj[static_cast<size_t>(u)].push_back(v);
                in_adj[static_cast<size_t>(v)].push_back(u);
                out_deg[static_cast<size_t>(u)] += 1;
            }
        }
    }

    if (has_self_loop) {
        *out_dag_acyclic = 0;
    } else {
        std::vector<int32_t> queue;
        queue.reserve(static_cast<size_t>(n_triggers));
        for (int32_t u = 0; u < n_triggers; ++u) {
            if (out_deg[static_cast<size_t>(u)] == 0) {
                out_trig_ranks[u] = 0;
                queue.push_back(u);
            }
        }
        size_t head = 0;
        while (head < queue.size()) {
            int32_t v = queue[head++];
            int32_t next_rank = out_trig_ranks[v] + 1;
            for (int32_t u : in_adj[static_cast<size_t>(v)]) {
                if (next_rank > out_trig_ranks[u]) {
                    out_trig_ranks[u] = next_rank;
                }
                out_deg[static_cast<size_t>(u)] -= 1;
                if (out_deg[static_cast<size_t>(u)] == 0) {
                    queue.push_back(u);
                }
            }
        }
        if (static_cast<int32_t>(queue.size()) == n_triggers) {
            *out_dag_acyclic = 1;
        } else {
            *out_dag_acyclic = 0;
            for (int32_t u = 0; u < n_triggers; ++u) {
                if (out_deg[static_cast<size_t>(u)] > 0) {
                    out_trig_ranks[u] = -1;
                }
            }
        }
    }

    // 3. AVX-512F 8-wide piece trigger expansion (`n_triggers` rounds, matching
    //    Lean `expandPieceFuel triggers.length` bit-for-bit).
#if defined(__AVX512F__)
    const __m512i vzero = _mm512_setzero_si512();
#endif
    for (int32_t round = 0; round < n_triggers; ++round) {
        for (int32_t t = 0; t < n_triggers; ++t) {
            const uint64_t sb = src_bit[static_cast<size_t>(t)];
            const uint64_t tr = trig_read_masks[t];
            const uint64_t tw = trig_write_masks[t];
            const uint8_t ta = trig_may_abort[t] ? 1u : 0u;

            int32_t i = 0;
#if defined(__AVX512F__)
            const __m512i vsb = _mm512_set1_epi64(static_cast<long long>(sb));
            const __m512i vtr = _mm512_set1_epi64(static_cast<long long>(tr));
            const __m512i vtw = _mm512_set1_epi64(static_cast<long long>(tw));

            for (; i + 8 <= n_pieces; i += 8) {
                __m512i pw = _mm512_loadu_si512(reinterpret_cast<const void*>(out_write_masks + i));
                __m512i hit = _mm512_and_si512(pw, vsb);
                __mmask8 fire_mask = _mm512_cmpneq_epu64_mask(hit, vzero);
                if (fire_mask != 0) {
                    __m512i pr = _mm512_loadu_si512(reinterpret_cast<const void*>(out_read_masks + i));
                    __m512i new_r = _mm512_mask_or_epi64(pr, fire_mask, pr, vtr);
                    __m512i new_w = _mm512_mask_or_epi64(pw, fire_mask, pw, vtw);
                    _mm512_storeu_si512(reinterpret_cast<void*>(out_read_masks + i), new_r);
                    _mm512_storeu_si512(reinterpret_cast<void*>(out_write_masks + i), new_w);
                    if (ta) {
                        uint32_t fm = static_cast<uint32_t>(fire_mask);
                        while (fm) {
                            unsigned long lane = 0;
#ifdef _MSC_VER
                            _BitScanForward(&lane, fm);
#else
                            lane = static_cast<unsigned long>(__builtin_ctz(fm));
#endif
                            out_may_abort[i + static_cast<int32_t>(lane)] = 1u;
                            fm &= (fm - 1u);
                        }
                    }
                }
            }
#endif
            for (; i < n_pieces; ++i) {
                if ((out_write_masks[i] & sb) != 0ULL) {
                    out_read_masks[i] |= tr;
                    out_write_masks[i] |= tw;
                    if (ta) out_may_abort[i] = 1u;
                }
            }
        }
    }

    return 0;
}

CHOPCERT_API int32_t cc_detect_sc_cycle_avx512(
    int32_t n_pieces,
    const uint32_t* piece_ids,
    const uint32_t* tx_ids,
    const uint64_t* read_masks,
    const uint64_t* write_masks,
    int32_t* out_witness_ids,
    int32_t witness_cap,
    int32_t* out_witness_len) {
    if (out_witness_len) *out_witness_len = 0;
    if (n_pieces < 0) return -1;
    if (n_pieces <= 1) return 0;
    if (!piece_ids || !tx_ids || !read_masks || !write_masks) return -2;

    const size_t N = static_cast<size_t>(n_pieces);
    const size_t raw_words = (N + 63u) / 64u;
    // Pad row stride to a multiple of 8 uint64_t words (512 bits / 1 ZMM vector).
    const size_t W = ((raw_words + 7u) / 8u) * 8u;

    // 1. Compress arbitrary tx_ids into dense indices 0..num_tx-1.
    std::unordered_map<uint32_t, int32_t> tx_map;
    tx_map.reserve(N * 2);
    std::vector<int32_t> dense_tx(N, 0);
    std::vector<std::vector<int32_t>> tx_pieces;
    for (size_t i = 0; i < N; ++i) {
        auto it = tx_map.find(tx_ids[i]);
        int32_t tidx = 0;
        if (it == tx_map.end()) {
            tidx = static_cast<int32_t>(tx_pieces.size());
            tx_map.emplace(tx_ids[i], tidx);
            tx_pieces.emplace_back();
        } else {
            tidx = it->second;
        }
        dense_tx[i] = tidx;
        tx_pieces[static_cast<size_t>(tidx)].push_back(static_cast<int32_t>(i));
    }

    // Fast path: if every transaction has <= 1 piece, no SC-cycle is possible (CH1 lemma).
    bool any_multi_piece_tx = false;
    for (const auto& grp : tx_pieces) {
        if (grp.size() >= 2u) {
            any_multi_piece_tx = true;
            break;
        }
    }
    if (!any_multi_piece_tx) return 0;

    // 2. Build padded 64-byte aligned arrays for AVX-512F 8-wide conflict matrix build.
    const size_t N_pad = ((N + 7u) / 8u) * 8u;
    AlignedU64Buf pad_tx(N_pad);
    AlignedU64Buf pad_r(N_pad);
    AlignedU64Buf pad_w(N_pad);
    AlignedU64Buf pad_rw(N_pad);
    for (size_t i = 0; i < N; ++i) {
        pad_tx.data[i] = static_cast<uint64_t>(dense_tx[i]);
        pad_r.data[i] = read_masks[i];
        pad_w.data[i] = write_masks[i];
        pad_rw.data[i] = read_masks[i] | write_masks[i];
    }
    for (size_t i = N; i < N_pad; ++i) {
        pad_tx.data[i] = 0xFFFFFFFFFFFFFFFFULL;
        pad_r.data[i] = 0ULL;
        pad_w.data[i] = 0ULL;
        pad_rw.data[i] = 0ULL;
    }

    // Conflict bitmatrix C_mat[N * W] (64-byte aligned per row).
    AlignedU64Buf c_mat(N * W);
#if defined(__AVX512F__)
    const __m512i vzero = _mm512_setzero_si512();
#endif

    for (size_t i = 0; i < N; ++i) {
        uint64_t* row = c_mat.data + i * W;
        const uint64_t wi = write_masks[i];
        const uint64_t ri = read_masks[i];
        if (wi == 0ULL && ri == 0ULL) continue;

#if defined(__AVX512F__)
        const __m512i vtx_i = _mm512_set1_epi64(static_cast<long long>(dense_tx[i]));
        const __m512i vw_i = _mm512_set1_epi64(static_cast<long long>(wi));
        const __m512i vr_i = _mm512_set1_epi64(static_cast<long long>(ri));

        for (size_t j = 0; j < N; j += 8u) {
            const __m512i vtx_j = _mm512_load_si512(reinterpret_cast<const void*>(pad_tx.data + j));
            const __mmask8 diff_tx = _mm512_cmpneq_epu64_mask(vtx_i, vtx_j);
            if (diff_tx == 0) continue;

            const __m512i vrw_j = _mm512_load_si512(reinterpret_cast<const void*>(pad_rw.data + j));
            const __m512i vw_j = _mm512_load_si512(reinterpret_cast<const void*>(pad_w.data + j));

            const __m512i ov1 = _mm512_and_si512(vw_i, vrw_j);
            const __m512i ov2 = _mm512_and_si512(vw_j, vr_i);
            const __m512i ov = _mm512_or_si512(ov1, ov2);
            const __mmask8 conf = static_cast<__mmask8>(diff_tx & _mm512_cmpneq_epu64_mask(ov, vzero));

            if (conf != 0) {
                uint64_t valid_bits = static_cast<uint64_t>(conf);
                if (j + 8u > N) {
                    const size_t rem = N - j;
                    valid_bits &= ((1ULL << rem) - 1ULL);
                }
                row[j >> 6] |= (valid_bits << (j & 63u));
            }
        }
#else
        const uint64_t tx_i = static_cast<uint64_t>(dense_tx[i]);
        for (size_t j = 0; j < N; ++j) {
            if (pad_tx.data[j] == tx_i) continue;
            if (((wi & pad_rw.data[j]) | (pad_w.data[j] & ri)) != 0ULL) {
                row[j >> 6] |= (1ULL << (j & 63u));
            }
        }
#endif
    }

    // 3. Build per-transaction piece bitset `tx_mask[T * W]` and unioned
    //    conflict row `tx_c_row[T * W]` using AVX-512F `_mm512_or_si512`.
    const size_t num_tx = tx_pieces.size();
    AlignedU64Buf tx_mask(num_tx * W);
    AlignedU64Buf tx_c_row(num_tx * W);

    for (size_t t = 0; t < num_tx; ++t) {
        uint64_t* tmask = tx_mask.data + t * W;
        uint64_t* tcrow = tx_c_row.data + t * W;
        for (int32_t pidx : tx_pieces[t]) {
            const size_t p = static_cast<size_t>(pidx);
            tmask[p >> 6] |= (1ULL << (p & 63u));
            const uint64_t* prow = c_mat.data + p * W;
#if defined(__AVX512F__)
            for (size_t w = 0; w < W; w += 8u) {
                __m512i acc = _mm512_load_si512(reinterpret_cast<const void*>(tcrow + w));
                __m512i add = _mm512_load_si512(reinterpret_cast<const void*>(prow + w));
                _mm512_store_si512(reinterpret_cast<void*>(tcrow + w), _mm512_or_si512(acc, add));
            }
#else
            for (size_t w = 0; w < W; ++w) {
                tcrow[w] |= prow[w];
            }
#endif
        }
    }

    // 4. Exact SC-cycle search over every multi-piece transaction T and start u in T.
    AlignedU64Buf reached(W);
    AlignedU64Buf frontier(W);
    AlignedU64Buf target(W);
    std::vector<uint8_t> tx_expanded(num_tx, 0);
    std::vector<int32_t> tx_parent(num_tx, -1);
    std::vector<int32_t> tx_entry_piece(num_tx, -1);

    for (size_t t = 0; t < num_tx; ++t) {
        if (tx_pieces[t].size() < 2u) continue;
        const uint64_t* tmask = tx_mask.data + t * W;

        for (int32_t u_idx : tx_pieces[t]) {
            const size_t u = static_cast<size_t>(u_idx);
            const uint64_t* u_crow = c_mat.data + u * W;

            // Quick check: if u has zero conflicts, it cannot start an SC-cycle.
            bool u_has_conf = false;
#if defined(__AVX512F__)
            for (size_t w = 0; w < W; w += 8u) {
                __m512i v = _mm512_load_si512(reinterpret_cast<const void*>(u_crow + w));
                if (_mm512_cmpneq_epu64_mask(v, vzero) != 0) {
                    u_has_conf = true;
                    break;
                }
            }
#else
            for (size_t w = 0; w < raw_words; ++w) {
                if (u_crow[w] != 0ULL) {
                    u_has_conf = true;
                    break;
                }
            }
#endif
            if (!u_has_conf) continue;

            // target = S_row[t] \ {u}
            std::memcpy(target.data, tmask, W * sizeof(uint64_t));
            target.data[u >> 6] &= ~(1ULL << (u & 63u));

            std::memcpy(reached.data, u_crow, W * sizeof(uint64_t));
            std::memcpy(frontier.data, u_crow, W * sizeof(uint64_t));
            std::fill(tx_expanded.begin(), tx_expanded.end(), 0u);
            std::fill(tx_parent.begin(), tx_parent.end(), -1);
            std::fill(tx_entry_piece.begin(), tx_entry_piece.end(), -1);
            tx_expanded[t] = 1u;

            // BFS over G_T = C U (S \ S(T)) using AVX-512F ZMM bitset ops.
            std::vector<int32_t> wave_txs;
            wave_txs.reserve(num_tx);

            while (true) {
                // Collect transactions newly touched in `frontier`.
                wave_txs.clear();
                for (size_t w = 0; w < raw_words; ++w) {
                    uint64_t bits = frontier.data[w];
                    while (bits != 0ULL) {
                        uint32_t b = ctz64(bits);
                        size_t p = (w << 6) + b;
                        bits &= (bits - 1ULL);
                        int32_t pt = dense_tx[p];
                        if (!tx_expanded[static_cast<size_t>(pt)]) {
                            tx_expanded[static_cast<size_t>(pt)] = 1u;
                            tx_entry_piece[static_cast<size_t>(pt)] = static_cast<int32_t>(p);
                            wave_txs.push_back(pt);
                        }
                    }
                }
                if (wave_txs.empty()) break;

                // Reset frontier for next wave.
                std::memset(frontier.data, 0, W * sizeof(uint64_t));

                for (int32_t cur_t : wave_txs) {
                    const uint64_t* cur_crow = tx_c_row.data + static_cast<size_t>(cur_t) * W;

                    // Test if `cur_crow` hits `target` (any v in T \ {u}) via AVX-512F!
                    int32_t hit_v = -1;
#if defined(__AVX512F__)
                    for (size_t w = 0; w < W; w += 8u) {
                        __m512i vc = _mm512_load_si512(reinterpret_cast<const void*>(cur_crow + w));
                        __m512i vt = _mm512_load_si512(reinterpret_cast<const void*>(target.data + w));
                        __m512i vand = _mm512_and_si512(vc, vt);
                        if (_mm512_cmpneq_epu64_mask(vand, vzero) != 0) {
                            for (size_t k = 0; k < 8u && (w + k) < raw_words; ++k) {
                                uint64_t m = cur_crow[w + k] & target.data[w + k];
                                if (m != 0ULL) {
                                    hit_v = static_cast<int32_t>(((w + k) << 6) + ctz64(m));
                                    break;
                                }
                            }
                            break;
                        }
                    }
#else
                    for (size_t w = 0; w < raw_words; ++w) {
                        uint64_t m = cur_crow[w] & target.data[w];
                        if (m != 0ULL) {
                            hit_v = static_cast<int32_t>((w << 6) + ctz64(m));
                            break;
                        }
                    }
#endif

                    if (hit_v >= 0) {
                        if (out_witness_ids && witness_cap >= 2 && out_witness_len) {
                            std::vector<int32_t> chain;
                            int32_t walk = cur_t;
                            size_t guard = 0;
                            while (walk >= 0 && static_cast<size_t>(walk) != t && guard < num_tx) {
                                chain.push_back(tx_entry_piece[static_cast<size_t>(walk)]);
                                walk = tx_parent[static_cast<size_t>(walk)];
                                ++guard;
                            }
                            std::reverse(chain.begin(), chain.end());
                            int32_t pos = 0;
                            if (pos < witness_cap) out_witness_ids[pos++] = static_cast<int32_t>(piece_ids[u]);
                            for (int32_t mid : chain) {
                                if (pos + 1 < witness_cap && mid >= 0) {
                                    out_witness_ids[pos++] = static_cast<int32_t>(piece_ids[static_cast<size_t>(mid)]);
                                }
                            }
                            if (pos < witness_cap) out_witness_ids[pos++] = static_cast<int32_t>(piece_ids[static_cast<size_t>(hit_v)]);
                            *out_witness_len = pos;
                        }
                        return 1;
                    }

                    // Otherwise update frontier |= (cur_crow & ~reached), reached |= cur_crow
#if defined(__AVX512F__)
                    for (size_t w = 0; w < W; w += 8u) {
                        __m512i vreach = _mm512_load_si512(reinterpret_cast<const void*>(reached.data + w));
                        __m512i vcur = _mm512_load_si512(reinterpret_cast<const void*>(cur_crow + w));
                        __m512i vnew = _mm512_andnot_si512(vreach, vcur);
                        if (_mm512_cmpneq_epu64_mask(vnew, vzero) != 0) {
                            __m512i vfront = _mm512_load_si512(reinterpret_cast<const void*>(frontier.data + w));
                            _mm512_store_si512(reinterpret_cast<void*>(frontier.data + w), _mm512_or_si512(vfront, vnew));
                            _mm512_store_si512(reinterpret_cast<void*>(reached.data + w), _mm512_or_si512(vreach, vnew));
                            // Record parent transaction strictly for unexpanded transactions (forest invariant).
                            alignas(64) uint64_t new_words[8];
                            _mm512_store_si512(reinterpret_cast<void*>(new_words), vnew);
                            for (size_t k = 0; k < 8u && (w + k) < raw_words; ++k) {
                                uint64_t nb = new_words[k];
                                while (nb != 0ULL) {
                                    uint32_t b = ctz64(nb);
                                    size_t np = ((w + k) << 6) + b;
                                    nb &= (nb - 1ULL);
                                    int32_t nt = dense_tx[np];
                                    if (!tx_expanded[static_cast<size_t>(nt)] &&
                                        tx_parent[static_cast<size_t>(nt)] == -1 &&
                                        static_cast<size_t>(nt) != t) {
                                        tx_parent[static_cast<size_t>(nt)] = cur_t;
                                    }
                                }
                            }
                        }
                    }
#else
                    for (size_t w = 0; w < raw_words; ++w) {
                        uint64_t nb = cur_crow[w] & ~reached.data[w];
                        if (nb != 0ULL) {
                            frontier.data[w] |= nb;
                            reached.data[w] |= nb;
                            while (nb != 0ULL) {
                                uint32_t b = ctz64(nb);
                                size_t np = (w << 6) + b;
                                nb &= (nb - 1ULL);
                                int32_t nt = dense_tx[np];
                                if (!tx_expanded[static_cast<size_t>(nt)] &&
                                    tx_parent[static_cast<size_t>(nt)] == -1 &&
                                    static_cast<size_t>(nt) != t) {
                                    tx_parent[static_cast<size_t>(nt)] = cur_t;
                                }
                            }
                        }
                    }
#endif
                }
            }
        }
    }

    return 0;
}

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
    int32_t* out_all_pairs_disjoint) {
    if (n_pieces < 0 || n_pairs < 0 || !out_rollback_safe ||
        !out_first_abort_violation || !out_all_pairs_disjoint) {
        return -1;
    }
    if (n_pieces > 0 && (!piece_idx || !piece_may_abort)) return -2;
    if (n_pairs > 0 && (!pair_a_read || !pair_a_write || !pair_b_read ||
                        !pair_b_write || !out_pair_disjoint)) {
        return -3;
    }

    // 1. Vectorized Rollback-First-Piece verification (16 x uint32_t per ZMM vector).
    *out_rollback_safe = 1;
    *out_first_abort_violation = -1;
    int32_t i = 0;
#if defined(__AVX512F__)
    const __m512i vzero32 = _mm512_setzero_si512();
    for (; i + 16 <= n_pieces; i += 16) {
        __m512i vpidx = _mm512_loadu_si512(reinterpret_cast<const void*>(piece_idx + i));
        __mmask16 nonzero_idx = _mm512_cmpneq_epu32_mask(vpidx, vzero32);
        if (nonzero_idx != 0) {
            uint32_t nz = static_cast<uint32_t>(nonzero_idx);
            while (nz) {
                unsigned long lane = 0;
#ifdef _MSC_VER
                _BitScanForward(&lane, nz);
#else
                lane = static_cast<unsigned long>(__builtin_ctz(nz));
#endif
                int32_t idx = i + static_cast<int32_t>(lane);
                if (piece_may_abort[idx] != 0u) {
                    *out_rollback_safe = 0;
                    *out_first_abort_violation = idx;
                    break;
                }
                nz &= (nz - 1u);
            }
            if (*out_rollback_safe == 0) break;
        }
    }
#endif
    if (*out_rollback_safe == 1) {
        for (; i < n_pieces; ++i) {
            if (piece_may_abort[i] != 0u && piece_idx[i] != 0u) {
                *out_rollback_safe = 0;
                *out_first_abort_violation = i;
                break;
            }
        }
    }

    // 2. AVX-512F 8-wide pairwise disjoint-footprint Lipton mover conflict-mask checker.
    *out_all_pairs_disjoint = 1;
    int32_t k = 0;
#if defined(__AVX512F__)
    const __m512i vzero64 = _mm512_setzero_si512();
    for (; k + 8 <= n_pairs; k += 8) {
        __m512i vra = _mm512_loadu_si512(reinterpret_cast<const void*>(pair_a_read + k));
        __m512i vwa = _mm512_loadu_si512(reinterpret_cast<const void*>(pair_a_write + k));
        __m512i vrb = _mm512_loadu_si512(reinterpret_cast<const void*>(pair_b_read + k));
        __m512i vwb = _mm512_loadu_si512(reinterpret_cast<const void*>(pair_b_write + k));

        __m512i vrwb = _mm512_or_si512(vrb, vwb);
        __m512i conf = _mm512_or_si512(_mm512_and_si512(vwa, vrwb), _mm512_and_si512(vwb, vra));
        __mmask8 conflict_mask = _mm512_cmpneq_epu64_mask(conf, vzero64);
        if (conflict_mask != 0) *out_all_pairs_disjoint = 0;
        for (int32_t lane = 0; lane < 8; ++lane) {
            out_pair_disjoint[k + lane] = ((conflict_mask & (1u << lane)) == 0u) ? 1u : 0u;
        }
    }
#endif
    for (; k < n_pairs; ++k) {
        uint64_t conf = (pair_a_write[k] & (pair_b_read[k] | pair_b_write[k])) |
                        (pair_b_write[k] & pair_a_read[k]);
        if (conf != 0ULL) {
            out_pair_disjoint[k] = 0u;
            *out_all_pairs_disjoint = 0;
        } else {
            out_pair_disjoint[k] = 1u;
        }
    }

    return 0;
}

CHOPCERT_API int32_t cc_sha256_canonical(
    const uint8_t* data,
    size_t len,
    char* out_hex_65) {
    if (!out_hex_65) return -1;
    if (len > 0 && !data) return -2;

    uint32_t state[8] = {
        0x6a09e667u, 0xbb67ae85u, 0x3c6ef372u, 0xa54ff53au,
        0x510e527fu, 0x9b05688cu, 0x1f83d9abu, 0x5be0cd19u
    };

    size_t full_blocks = len / 64u;
    for (size_t b = 0; b < full_blocks; ++b) {
        sha256_compress(state, data + b * 64u);
    }

    uint8_t tail[128];
    std::memset(tail, 0, sizeof(tail));
    size_t rem = len % 64u;
    if (rem > 0) {
        std::memcpy(tail, data + full_blocks * 64u, rem);
    }
    tail[rem] = 0x80u;
    size_t total_tail = (rem < 56u) ? 64u : 128u;
    uint64_t bit_len = static_cast<uint64_t>(len) * 8ULL;
    for (int i = 0; i < 8; ++i) {
        tail[total_tail - 8u + static_cast<size_t>(i)] =
            static_cast<uint8_t>((bit_len >> (56 - i * 8)) & 0xFFu);
    }
    sha256_compress(state, tail);
    if (total_tail == 128u) {
        sha256_compress(state, tail + 64u);
    }

    static constexpr char kHex[] = "0123456789abcdef";
    for (int i = 0; i < 8; ++i) {
        uint32_t v = state[i];
        for (int n = 0; n < 8; ++n) {
            out_hex_65[i * 8 + n] = kHex[(v >> (28 - n * 4)) & 0xFu];
        }
    }
    out_hex_65[64] = '\0';
    return 0;
}

}  // extern "C"
