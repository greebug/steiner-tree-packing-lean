import Kriesell

namespace Kriesell
open KriesellPilot

theorem packing_raise {k L U : Nat} (h : SteinerPackingStmt k L) (hle : L ≤ U) :
    SteinerPackingStmt k U := by
  intro n m G S hs hc
  exact h n m G S hs (fun X hx => Nat.le_trans hle (hc X hx))

theorem B_of_C (c : ClaimC_Stmt) : ClaimB_Stmt :=
  fun k hk => packing_raise (c k hk) (L_C_le_L_B k hk)

def LowerCase : Prop :=
  ∀ k : Nat, 26 ≤ k → L_C k < 5*k → SteinerPackingStmt k (L_C k)

theorem C_of_B_and_lower (b : ClaimB_Stmt) (lo : LowerCase) : ClaimC_Stmt := by
  intro k hk
  by_cases h : 5*k ≤ L_C k
  · exact packing_raise (b k hk) (L_B_min k _ (L_C_odd k) h)
  · have h26 : 26 ≤ k := by
      have ho := L_C_odd k
      have hc := L_C_ge k
      omega
    exact lo k h26 (by omega)

end Kriesell
