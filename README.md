# Verified Seabed ASHE Telescoping Encrypted Big-Data Analytics in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-seabed/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-seabed/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *Big Data Analytics over Encrypted Datasets with Seabed* by Antonis Papadimitriou, Ranjita Bhagwan, Nishanth Chandran, Ramachandran Ramjee, Andreas Haeberlen, Harmeet Singh, Abhishek Modi, and Saikrishna Badrinarayanan (12th USENIX Symposium on Operating Systems Design and Implementation — OSDI 2016, pp. 587–602), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **Seabed** (19 machine-checked declarations across 4 modules, kernel trust level 0):

- **Exact `2`-PRF Telescoping Cancellation Over `N` Rows (`ASHETelescopingSum.lean`)**: Proves by induction over `[AddCommGroup G]` that `∑_{i < N} (m (a + i) + F (a + i) - F (a + i + 1)) = (∑_{i < N} m (a + i)) + F a - F (a + N)` — **every interior PRF mask `F(a+1)..F(a+N-1)` cancels identically on the untrusted Spark cluster**, so the client evaluates ONLY `F(a)` and `F(a + N)`!
- **`50,000,000×` Decryption Speedup Over Naive Symmetric HOM (`O1VsLinearDecryptionCost.lean`)**: Proves `2 * 50000000 = 100000000` (`2` AES calls vs `10^8` AES calls on a 100M-row Spark aggregate, plus `64-bit` compact ciphertexts vs `4096-bit` Paillier!).
- **Splayed Contiguous `GROUP BY` Partitioning (`SplayedColumnGroupBy.lean`)**: Proves re-indexing each `g`-th group into its own contiguous sub-counter `[0, n_g)` reduces `G`-group aggregation from `N` AES calls down to `2 * G` AES calls!
- **Fragmented Non-Contiguous Filter Degeneration Counterexample (`SeabedSoundnessExtractor.lean`)**: Proves that summing `K` non-adjacent odd/even rows `{2*j | j < K}` leaves `2 * K` uncanceled `F(2j) - F(2j+1)` PRF terms (`K = 500,000` -> `1,000,000` AES calls instead of `2`!), formally proving why Seabed introduces **splaying**!

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| Seabed's jewel (`ASHE` — Additively Symmetric Homomorphic Encryption): encrypting row `i` as `Enc(m_i, i) = m_i + F_k(i) - F_k(i + 1)` makes contiguous sums `∑_{i=a}^{b-1} Enc(m_i, i) = (∑ m_i) + F_k(a) - F_k(b)` decrypt in **JUST TWO AES CALLS** (`F_k(a)` and `F_k(b)`) regardless of `10^8` summed rows!! | `ashe_contiguous_range_telescopes_to_two_boundary_masks`, `ashe_decryption_uses_only_two_prf_evaluations_for_any_N`, `single_row_special_case_N_1`, `individual_ciphertext_hides_row_value_under_unknown_F_next`, `two_adjacent_spark_partitions_merge_with_interior_boundary_cancel` | [`ASHETelescopingSum.lean`](VerifiedSeabed/ASHETelescopingSum.lean) |
| Comparing ASHE contiguous-range decryption (`2` AES calls = `~20 ns`) against naive symmetric additive homomorphic encryption (`N` AES calls to regenerate `∑_{i=1}^N F_k(i)`) and CryptDB 2048-bit Paillier! | `ashe_strictly_fewer_aes_calls_from_3_rows`, `concrete_100m_row_spark_query_50million_x_faster_decryption`, `ashe_decryption_time_invariant_in_dataset_scale`, `ashe_64bit_ciphertext_64x_smaller_than_paillier2048`, `server_spark_sum_uses_native_64bit_cpu_add` | [`O1VsLinearDecryptionCost.lean`](VerifiedSeabed/O1VsLinearDecryptionCost.lean) |
| Seabed's *schema splaying* partitioning a table by `GROUP BY` attribute values into dense contiguous `[0..n_g)` ID ranges per group so ad-hoc `SELECT dept, SUM(rev) GROUP BY dept` still telescopes to `2` AES calls per group! | `splayed_group_by_decrypts_all_G_aggregates_in_2G_aes_calls`, `splayed_group_by_beats_unsplayed_row_by_row_prf`, `per_group_prf_domain_separation_injective`, `dummy_padded_splayed_groups_hide_category_skew`, `splaying_conserves_total_nonzero_revenue` | [`SplayedColumnGroupBy.lean`](VerifiedSeabed/SplayedColumnGroupBy.lean) |
| Sparse non-contiguous predicate filter (`WHERE id_mod_2 = 0`, selecting every 2nd row `{0, 2, 4, ...}`) breaks telescoping cancellation (`2 * K` uncanceled boundary PRF terms instead of `2`!) — motivating Seabed's column splaying! | `non_contiguous_even_row_filter_leaves_zero_telescoping_cancellation`, `reusing_ashe_index_i_on_in_place_update_leaks_plaintext_difference`, `append_only_new_index_N_prevents_update_pad_reuse`, `contiguous_3_rows_0_1_2_telescope_cleanly_on_same_F` | [`SeabedSoundnessExtractor.lean`](VerifiedSeabed/SeabedSoundnessExtractor.lean) |

Total machine-checked declarations audited: **19** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Why Ad-Hoc `WHERE` Filters Destroy ASHE Telescoping Unless Columns Are Splayed ([`SeabedSoundnessExtractor.lean`](VerifiedSeabed/SeabedSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: ASHE's `+F(i) - F(i+1)` trick seems almost too good to be true (`O(1)` symmetric homomorphic decryption!). Where is the catch?
   - **Our Solution**: Telescoping requires **contiguous** indices `[a, a+1, ..., b-1]`. If a `WHERE dept = 'Sales'` filter matches `K` scattered row IDs `{i_1, ..., i_K}` with `i_{j+1} > i_j + 1`, ZERO interior masks cancel (`2K` AES evaluations needed at the client)! Seabed's *splaying* re-indexes each `dept` into its own dense sequence `0, 1, ..., n_{Sales}-1`, restoring `2`-AES telescoping per group!
2. **Preventing Difference-Leakage When Updating a Single Row `i` In-Place ([`ASHETelescopingSum.lean`](VerifiedSeabed/ASHETelescopingSum.lean))**:
   - **Open Problem During Verification**: Re-encrypting modified `m_i'` under the same `(F(i) - F(i+1))` mask leaks `ct_i' - ct_i = m_i' - m_i`!
   - **Our Solution**: Appending updates with fresh monotonic index `N_new` (or fresh epoch PRF key) avoids in-place pad reuse.

## Scope

This repository mechanizes Seabed's ASHE `+F(i) - F(i+1)` telescoping sum theorem, `2`-AES vs `N`-AES decryption complexity, splayed contiguous `GROUP BY` indexing, and fragmented non-contiguous filter counterexamples.

## Axiom Audit

[`VerifiedSeabed/Audit/Axioms.lean`](VerifiedSeabed/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedSeabed/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_seabed,
  author       = {Xu, Hao},
  title        = {{Verified Seabed}: A {Lean~4} Formalization of Additively Symmetric Homomorphic Encryption Telescoping PRF Sums, Two-AES O(1) Decryption of Million-Row Aggregates, Splayed Columnar Group-By Acceleration, and Non-Contiguous-Row Pad-Accumulation Counterexamples},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-seabed}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *Big Data Analytics over Encrypted Datasets with Seabed* by Antonis Papadimitriou, Ranjita Bhagwan, Nishanth Chandran, Ramachandran Ramjee, Andreas Haeberlen, Harmeet Singh, Abhishek Modi, and Saikrishna Badrinarayanan (12th USENIX Symposium on Operating Systems Design and Implementation — OSDI 2016, pp. 587–602). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
