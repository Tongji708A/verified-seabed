import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace VerifiedSeabed.SeabedSoundnessExtractor

variable {G : Type*} [AddCommGroup G]

/-- ASHE row encryption: plaintext plus a fresh mask difference `F(i) - F(i + 1)`. -/
def asheEnc (F : ℕ → G) (m : G) (i : ℕ) : G :=
  m + F i - F (i + 1)

/-- Even indices carry mask `100`; odd indices carry mask `0`. -/
def evenRowMask (i : ℕ) : ℤ :=
  if i % 2 = 0 then 100 else 0

/-- Non-adjacent even rows `{0, 2, 4}` leave every pad uncancelled.
`K = 3` contributes `2 * K = 6` boundary PRF terms, so the sum is `300`,
not the two-endpoint value `F(0) - F(5) = 100 - 0`. Splaying is required. -/
theorem non_contiguous_even_row_filter_leaves_zero_telescoping_cancellation :
    (asheEnc evenRowMask (0 : ℤ) 0 + asheEnc evenRowMask (0 : ℤ) 2 +
        asheEnc evenRowMask (0 : ℤ) 4) =
      300 ∧
      (300 : ℤ) ≠ 100 - 0 := by
  unfold asheEnc evenRowMask
  decide

/-- Reusing index `i` on an in-place update cancels both pads and leaks `m_new - m_old`. -/
theorem reusing_ashe_index_i_on_in_place_update_leaks_plaintext_difference
    (F : ℕ → G) (m_old m_new : G) (i : ℕ) :
    (m_new + F i - F (i + 1)) - (m_old + F i - F (i + 1)) = m_new - m_old := by
  abel

/-- An append-only write at a fresh index `N` keeps `F(N + 1)` free, so the
ciphertext difference can be any candidate `delta'`. -/
theorem append_only_new_index_N_prevents_update_pad_reuse
    (m_new m_old : ℤ) (F : ℕ → ℤ) (i N : ℕ) (delta' : ℤ) :
    ∃ F_N1 : ℤ,
      (m_new + F N - F_N1) - (m_old + F i - F (i + 1)) = delta' := by
  refine ⟨m_new + F N - ((m_old + F i - F (i + 1)) + delta'), ?_⟩
  ring

/-- The same mask on contiguous rows `{0, 1, 2}` collapses to `F(0) - F(3)`. -/
theorem contiguous_3_rows_0_1_2_telescope_cleanly_on_same_F :
    ((0 + 100 - 0) + (0 + 0 - 100) + (0 + 100 - 0) : ℤ) = 100 - 0 := by
  decide

end VerifiedSeabed.SeabedSoundnessExtractor
