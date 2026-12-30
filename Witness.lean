import KriesellBC
example : KriesellPilot.SteinerPackingStmt 2 6 := Kriesell.claimA
example : KriesellPilot.ClaimB_Stmt := Kriesell.claimB
example : KriesellPilot.ClaimC_Stmt := Kriesell.claimC
#print axioms Kriesell.claimA
#print axioms Kriesell.claimB
#print axioms Kriesell.claimC

-- Theorem 1.3 with the full quantifiers of the paper.
theorem Kriesell.allOdd (k L : Nat) (hk : 3 ≤ k) (hodd : L % 2 = 1) (hge : 5 * k ≤ L) :
    KriesellPilot.SteinerPackingStmt k L :=
  Kriesell.packing_raise (Kriesell.claimB k hk) (KriesellPilot.L_B_min k L hodd hge)
#print axioms Kriesell.allOdd
