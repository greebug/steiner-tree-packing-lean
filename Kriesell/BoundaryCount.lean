import Kriesell.Pilot

namespace Kriesell

/-- Numerical step of Lemma 2.3. p and r are the two partition sizes,
q the size of their common refinement, e the available crossing count.
The incidence estimate and the partition hypotheses still need graph proofs. -/
theorem boundary_count (q e p r t₁ t₂ : Nat)
    (hp : p ≤ q) (hr : r ≤ q)
    (hp' : 0 < t₁ → p < q) (hr' : 0 < t₂ → r < q)
    (h₁ : t₁ ≤ 5) (h₂ : t₂ ≤ 5) (ht : t₁ + t₂ ≤ 6)
    (hinc : 6 * q ≤ 3 * e + 6 + t₁ + t₂) :
    p + r ≤ e + 2 := by
  by_cases h : 0 < t₁ <;> by_cases g : 0 < t₂ <;> omega

end Kriesell
