import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Abel

namespace VerifiedSeabed.ASHETelescopingSum

variable {G : Type*} [AddCommGroup G]

/-- ASHE row encryption: plaintext plus a fresh mask difference `F(i) - F(i + 1)`. -/
def asheEnc (F : ℕ → G) (m : G) (i : ℕ) : G :=
  m + F i - F (i + 1)

/-- A contiguous ASHE sum collapses to the two endpoint masks. -/
theorem ashe_contiguous_range_telescopes_to_two_boundary_masks
    (F : ℕ → G) (m : ℕ → G) (a N : ℕ) :
    ∑ i ∈ Finset.range N, (m (a + i) + F (a + i) - F (a + i + 1)) =
      (∑ i ∈ Finset.range N, m (a + i)) + F a - F (a + N) := by
  induction N with
  | zero =>
    simp only [Finset.sum_range_zero, Nat.add_zero]
    abel
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    rw [Nat.add_assoc a N 1]
    abel

/-- Decrypting `N` rows needs only the two boundary PRF evaluations. -/
theorem ashe_decryption_uses_only_two_prf_evaluations_for_any_N
    (F : ℕ → G) (m : ℕ → G) (a N : ℕ) :
    (∑ i ∈ Finset.range N, asheEnc F (m (a + i)) (a + i)) - F a + F (a + N) =
      ∑ i ∈ Finset.range N, m (a + i) := by
  unfold asheEnc
  rw [ashe_contiguous_range_telescopes_to_two_boundary_masks]
  abel

/-- One row decrypts with the two masks that bound that row. -/
theorem single_row_special_case_N_1 (F : ℕ → G) (val : G) (a : ℕ) :
    asheEnc F val a - F a + F (a + 1) = val := by
  unfold asheEnc
  abel

/-- Any candidate plaintext is consistent with a ciphertext once `F(i+1)` is free. -/
theorem individual_ciphertext_hides_row_value_under_unknown_F_next
    (ct F_i m' : G) (F_next : G) (hF : F_next = m' + F_i - ct) :
    m' + F_i - F_next = ct := by
  rw [hF]
  abel

/-- Adjacent Spark partitions cancel the shared interior boundary mask. -/
theorem two_adjacent_spark_partitions_merge_with_interior_boundary_cancel
    (sum1 sum2 : G) (F : ℕ → G) (mid N : ℕ) :
    ((sum1 + F 0 - F mid) + (sum2 + F mid - F N) : G) =
      (sum1 + sum2) + F 0 - F N := by
  abel

end VerifiedSeabed.ASHETelescopingSum
