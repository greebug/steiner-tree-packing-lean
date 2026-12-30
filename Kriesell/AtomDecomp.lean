/-
  work/WS1_AtomDecomp_Proto.lean
  Draft prototype for `Kriesell/AtomDecomp.lean` (Contract 3 of `work/INTERFACES.md`):
  - Strengthened inductive target `HasTightUnusedSteinerPacking` / `TightUnusedAt`
  - Parametric minimal counterexample structure `IsMinCounterexampleBC` & `MinCEStructure`
    using `Kriesell.OddSplitting.terminal_splitting_off_graphOps_allL` directly
  - Abstract atom interfaces (`RootAtomInstance`, `RootAtomSolution`, `ChildAtomInstance`,
    `ChildAtomSolution`, `ChildAtomPlan`) and transparent concrete extractions
    `extractRootAtom` and `extractChildAtom`

  Pure Lean 4 core (`import Kriesell.GraphOps`, `import Kriesell.Menger`,
  `import Kriesell.OddSplitting` only): ZERO Mathlib, ZERO `sorry`,
  ZERO custom axioms, ZERO `native_decide`.
-/

import Kriesell.GraphOps
import Kriesell.Menger
import Kriesell.OddSplitting

namespace Kriesell

open KriesellPilot

/-! ## Section 1: Public `listSum`, `countP` Injection Tools, and Strengthened Packing Predicate -/

/-- Sum of a `Nat`-valued function over a list. -/
def listSum {α : Type u} (l : List α) (f : α → Nat) : Nat :=
  match l with
  | [] => 0
  | a :: t => f a + listSum t f

theorem listSum_congr {α : Type u} {f g : α → Nat} :
    ∀ (l : List α), (∀ a ∈ l, f a = g a) → listSum l f = listSum l g
  | [], _ => rfl
  | a :: t, h => by
    simp only [listSum]
    rw [h a (List.Mem.head _), listSum_congr t (fun b hb => h b (List.Mem.tail _ hb))]

theorem listSum_add {α : Type u} (f g : α → Nat) :
    ∀ l : List α, listSum l (fun a => f a + g a) = listSum l f + listSum l g
  | [] => rfl
  | a :: t => by
    have ih := listSum_add f g t
    simp only [listSum]
    omega

theorem listSum_le {α : Type u} {f g : α → Nat} :
    ∀ (l : List α), (∀ a ∈ l, f a ≤ g a) → listSum l f ≤ listSum l g
  | [], _ => Nat.le_refl 0
  | a :: t, h => by
    have ha := h a (List.Mem.head _)
    have ht := listSum_le t (fun b hb => h b (List.Mem.tail _ hb))
    simp only [listSum]
    omega

theorem listSum_mul_left {α : Type u} (c : Nat) (f : α → Nat) :
    ∀ l : List α, listSum l (fun a => c * f a) = c * listSum l f
  | [] => by simp [listSum]
  | a :: t => by
    have ih := listSum_mul_left c f t
    simp only [listSum]
    rw [ih, Nat.mul_add]

theorem listSum_zero {α : Type u} :
    ∀ l : List α, listSum l (fun _ => 0) = 0
  | [] => rfl
  | _ :: t => by simp [listSum, listSum_zero t]

theorem listSum_const {α : Type u} (c : Nat) :
    ∀ l : List α, listSum l (fun _ => c) = l.length * c
  | [] => by simp [listSum]
  | _ :: t => by
    simp only [listSum, List.length_cons, listSum_const c t, Nat.succ_mul]
    omega

theorem listSum_b2n {α : Type u} (p : α → Bool) :
    ∀ l : List α, listSum l (fun a => b2n (p a)) = l.countP p
  | [] => rfl
  | a :: t => by
    rw [countP_cons_b2n]
    simp only [listSum]
    rw [listSum_b2n p t]

theorem listSum_swap {α : Type u} {β : Type v} (f : α → β → Nat) :
    ∀ (l1 : List α) (l2 : List β),
      listSum l1 (fun a => listSum l2 (fun b => f a b)) =
      listSum l2 (fun b => listSum l1 (fun a => f a b))
  | [], l2 => by
    simp only [listSum]
    exact (listSum_zero l2).symm
  | a :: t1, l2 => by
    simp only [listSum]
    rw [listSum_swap f t1 l2, ← listSum_add]

theorem listSum_map {α : Type u} {β : Type v} (g : α → β) (f : β → Nat) :
    ∀ l : List α, listSum (l.map g) f = listSum l (fun a => f (g a))
  | [] => rfl
  | a :: t => by
    simp only [List.map_cons, listSum]
    rw [listSum_map g f t]

theorem listSum_append {α : Type u} (f : α → Nat) :
    ∀ (l1 l2 : List α), listSum (l1 ++ l2) f = listSum l1 f + listSum l2 f
  | [], l2 => by simp [listSum]
  | a :: t, l2 => by
    simp only [List.cons_append, listSum, listSum_append f t l2]
    omega

theorem countP_append {α : Type u} (p : α → Bool) :
    ∀ (l1 l2 : List α), (l1 ++ l2).countP p = l1.countP p + l2.countP p
  | [], l2 => by simp
  | a :: t, l2 => by
    simp only [List.cons_append, countP_cons_b2n, countP_append p t l2]
    omega

theorem listSum_finRange_ite_beq {k : Nat} (a : Fin k) (f : Fin k → Nat) :
    listSum (List.finRange k) (fun i => if i == a then f i else 0) = f a := by
  have h1 : listSum (List.finRange k) (fun i => if i == a then f i else 0) =
      listSum (List.finRange k) (fun i => f a * b2n (i == a)) := by
    apply listSum_congr
    intro i _
    cases h : (i == a)
    · simp [b2n]
    · have heq : i = a := beq_iff_eq.mp h
      subst heq
      simp [b2n]
  rw [h1, listSum_mul_left, listSum_b2n, countP_finRange_beq, Nat.mul_one]

theorem countP_finRange_beq_and {k : Nat} (a : Fin k) (q : Fin k → Bool) :
    (List.finRange k).countP (fun i => (i == a) && q i) = b2n (q a) := by
  rw [← listSum_b2n]
  have h : listSum (List.finRange k) (fun i => b2n ((i == a) && q i)) =
      listSum (List.finRange k) (fun i => if i == a then b2n (q i) else 0) := by
    apply listSum_congr
    intro i _
    cases (i == a) <;> simp [b2n]
  rw [h, listSum_finRange_ite_beq]

theorem countP_finRange_pair_and {k : Nat} {a b : Fin k} (hab : a ≠ b) (q : Fin k → Bool) :
    (List.finRange k).countP (fun i => ((i == a) || (i == b)) && q i) =
      b2n (q a) + b2n (q b) := by
  rw [← listSum_b2n]
  have h : listSum (List.finRange k) (fun i => b2n (((i == a) || (i == b)) && q i)) =
      listSum (List.finRange k) (fun i => b2n ((i == a) && q i) + b2n ((i == b) && q i)) := by
    apply listSum_congr
    intro i _
    cases ha : (i == a) <;> cases hb : (i == b)
    · simp [b2n]
    · simp [b2n]
    · simp [b2n]
    · exact absurd ((beq_iff_eq.mp ha).symm.trans (beq_iff_eq.mp hb)) hab
  rw [h, listSum_add, listSum_b2n, listSum_b2n, countP_finRange_beq_and, countP_finRange_beq_and]

theorem countP_finRange_triple_and {k : Nat} {a b c : Fin k}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (q : Fin k → Bool) :
    (List.finRange k).countP (fun i => (((i == a) || (i == b)) || (i == c)) && q i) =
      b2n (q a) + b2n (q b) + b2n (q c) := by
  rw [← listSum_b2n]
  have h : listSum (List.finRange k) (fun i => b2n ((((i == a) || (i == b)) || (i == c)) && q i)) =
      listSum (List.finRange k) (fun i =>
        (b2n ((i == a) && q i) + b2n ((i == b) && q i)) + b2n ((i == c) && q i)) := by
    apply listSum_congr
    intro i _
    cases ha : (i == a) <;> cases hb : (i == b) <;> cases hc : (i == c)
    · simp [b2n]
    · simp [b2n]
    · simp [b2n]
    · exact absurd ((beq_iff_eq.mp hb).symm.trans (beq_iff_eq.mp hc)) hbc
    · simp [b2n]
    · exact absurd ((beq_iff_eq.mp ha).symm.trans (beq_iff_eq.mp hc)) hac
    · exact absurd ((beq_iff_eq.mp ha).symm.trans (beq_iff_eq.mp hb)) hab
    · exact absurd ((beq_iff_eq.mp ha).symm.trans (beq_iff_eq.mp hb)) hab
  rw [h, listSum_add, listSum_add, listSum_b2n, listSum_b2n, listSum_b2n,
      countP_finRange_beq_and, countP_finRange_beq_and, countP_finRange_beq_and]

theorem noDup_length_le_of_subset {β : Type v} [BEq β] [LawfulBEq β] :
    ∀ {l1 l2 : List β}, NoDup l1 → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length
  | [], _, _, _ => Nat.zero_le _
  | a :: t, l2, .cons hnot hnd, hsub => by
    have ha : a ∈ l2 := hsub a (List.Mem.head _)
    let l2' := l2.filter (fun x => x != a)
    have hsub' : ∀ x ∈ t, x ∈ l2' := by
      intro x hx
      refine List.mem_filter.mpr ⟨hsub x (List.Mem.tail _ hx), ?_⟩
      exact bne_eq_true_of_ne (fun heq => hnot (heq ▸ hx))
    have ih := noDup_length_le_of_subset hnd hsub'
    have hlt : l2'.length < l2.length := by
      dsimp only [l2']
      rw [length_filter_eq_countP]
      have hlt' := countP_lt_of_imp_strict (fun x => x != a) (fun _ => true)
        (fun _ _ => rfl) ⟨a, ha, rfl, by simp⟩
      rwa [countP_eq_length_of_true _ (fun _ => rfl)] at hlt'
    simp only [List.length_cons]
    omega

theorem noDup_map_on_list {α : Type u} {β : Type v} (f : α → β) :
    ∀ {l : List α}, NoDup l → (∀ a1 ∈ l, ∀ a2 ∈ l, f a1 = f a2 → a1 = a2) → NoDup (l.map f)
  | [], .nil, _ => .nil
  | a :: t, .cons hnot hnd, hinj =>
    .cons (fun hmem => by
      have ⟨b, hb, hfb⟩ := List.mem_map.mp hmem
      have hab : b = a := hinj b (List.Mem.tail _ hb) a (List.Mem.head _) hfb
      exact hnot (hab ▸ hb))
      (noDup_map_on_list f hnd (fun x hx y hy =>
        hinj x (List.Mem.tail _ hx) y (List.Mem.tail _ hy)))

/-- Injectivity lower bound on `List.countP`: an injection from `{a ∈ l1 | p a}` into
    `{b ∈ l2 | q b}` proves `l1.countP p ≤ l2.countP q`. -/
theorem countP_le_of_inj_map {α : Type u} {β : Type v} [BEq β] [LawfulBEq β]
    (l1 : List α) (l2 : List β) (p : α → Bool) (q : β → Bool) (f : α → β)
    (hnd1 : NoDup l1)
    (hmem : ∀ a ∈ l1, p a = true → f a ∈ l2)
    (hpred : ∀ a ∈ l1, p a = true → q (f a) = true)
    (hinj : ∀ a1 ∈ l1, ∀ a2 ∈ l1, p a1 = true → p a2 = true → f a1 = f a2 → a1 = a2) :
    l1.countP p ≤ l2.countP q := by
  have hndf : NoDup ((l1.filter p).map f) := by
    apply noDup_map_on_list f (noDup_filter p hnd1)
    intro a1 h1 a2 h2 hfeq
    have ⟨hm1, hp1⟩ := List.mem_filter.mp h1
    have ⟨hm2, hp2⟩ := List.mem_filter.mp h2
    exact hinj a1 hm1 a2 hm2 hp1 hp2 hfeq
  have hsub : ∀ b ∈ (l1.filter p).map f, b ∈ l2.filter q := by
    intro b hb
    have ⟨a, ha, hfa⟩ := List.mem_map.mp hb
    have ⟨hma, hpa⟩ := List.mem_filter.mp ha
    rw [← hfa]
    exact List.mem_filter.mpr ⟨hmem a hma hpa, hpred a hma hpa⟩
  have hle := noDup_length_le_of_subset hndf hsub
  rw [List.length_map, length_filter_eq_countP, length_filter_eq_countP] at hle
  exact hle

theorem b2n_any_le_listSum {α : Type u} (p : α → Bool) :
    ∀ l : List α, b2n (l.any p) ≤ listSum l (fun a => b2n (p a))
  | [] => Nat.le_refl 0
  | a :: t => by
    have ih := b2n_any_le_listSum p t
    simp only [List.any_cons, listSum]
    unfold b2n at ih ⊢
    cases p a
    · cases h2 : t.any p
      · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte]; omega
      · rw [h2] at ih
        simp only [↓reduceIte] at ih
        simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte]
        omega
    · simp only [Bool.true_or, ↓reduceIte]; omega

theorem noDup_append {α : Type u} :
    ∀ {l1 l2 : List α}, NoDup l1 → NoDup l2 → (∀ x, x ∈ l1 → x ∉ l2) → NoDup (l1 ++ l2)
  | [], _, _, h2, _ => h2
  | a :: t, l2, .cons hnot h1, h2, hdisj =>
    .cons (fun hmem => by
      cases List.mem_append.mp hmem with
      | inl ht => exact hnot ht
      | inr h2m => exact hdisj a (List.Mem.head _) h2m)
      (noDup_append h1 h2 (fun x hx => hdisj x (List.Mem.tail _ hx)))

/-- Every tight terminal `s ∈ S` (`cutDeg G s = L`) has at least `k - 2` unused incident edges. -/
def TightUnusedAt {n m k : Nat} (G : Multigraph n m) (S : Fin n → Bool) (L : Nat)
    (T : Fin k → Subgraph G) : Prop :=
  ∀ s : Fin n, S s = true → cutDeg G s = L →
    k - 2 ≤ (List.finRange m).countP (fun e =>
      G.crosses (fun x => x == s) e &&
      !((List.finRange k).any (fun i => (T i).edges e)))

/-- Strengthened inductive packing predicate for Claims B and C (`k ≥ 3`). -/
def HasTightUnusedSteinerPacking {n m : Nat} (G : Multigraph n m) (S : Fin n → Bool)
    (k L : Nat) : Prop :=
  ∃ T : Fin k → Subgraph G,
    (∀ i : Fin k, IsSteinerTree G S (T i)) ∧
    (∀ i j : Fin k, i ≠ j → ∀ e : Fin m, (T i).edges e = true → (T j).edges e = false) ∧
    TightUnusedAt G S L T

theorem hasSteinerTreePacking_of_tightUnused {n m k L : Nat}
    {G : Multigraph n m} {S : Fin n → Bool}
    (h : HasTightUnusedSteinerPacking G S k L) : HasSteinerTreePacking G S k :=
  have ⟨T, ht, hd, _⟩ := h
  ⟨T, ht, hd⟩

/-- Extract `k` edge-disjoint `S`-Steiner trees preserving `TightUnusedAt`
    from `k` edge-disjoint connected subgraphs spanning `S`. -/
theorem tightPacking_of_edgeDisjoint_connected {n m k L : Nat}
    {G : Multigraph n m} {S : Fin n → Bool}
    (H : Fin k → Subgraph G)
    (hconn : ∀ i : Fin k, (H i).IsConnected)
    (hS : ∀ i : Fin k, ∀ s : Fin n, S s = true → (H i).verts s = true)
    (hdisj : ∀ i j : Fin k, i ≠ j → ∀ e : Fin m, (H i).edges e = true → (H j).edges e = false)
    (hunused : TightUnusedAt G S L H) :
    HasTightUnusedSteinerPacking G S k L := by
  have hex : ∀ i : Fin k, ∃ T : Subgraph G,
      IsSteinerTree G S T ∧
      (∀ x, T.verts x = true → (H i).verts x = true) ∧
      (∀ e, T.edges e = true → (H i).edges e = true) :=
    fun i => (H i).extractTree S (hconn i) (hS i)
  let T : Fin k → Subgraph G := fun i => Classical.choose (hex i)
  have hT_sub : ∀ i e, (T i).edges e = true → (H i).edges e = true :=
    fun i e he => (Classical.choose_spec (hex i)).2.2 e he
  refine ⟨T, fun i => (Classical.choose_spec (hex i)).1, ?_, ?_⟩
  · intro i j hij e hei
    have hHi : (H i).edges e = true := hT_sub i e hei
    have hHj : (H j).edges e = false := hdisj i j hij e hHi
    cases hej : (T j).edges e
    · rfl
    · have := hT_sub j e hej; rw [hHj] at this; cases this
  · intro s hs hdeg
    have hle := hunused s hs hdeg
    refine Nat.le_trans hle (countP_le_of_imp _ _ ?_ (List.finRange m))
    intro e he
    have ⟨hcr, hnu⟩ := Bool.and_eq_true_iff.mp he
    refine Bool.and_eq_true_iff.mpr ⟨hcr, ?_⟩
    cases ha : (List.finRange k).any (fun i => (T i).edges e)
    · rfl
    · exfalso
      have ⟨i, _, hi⟩ := List.any_eq_true.mp ha
      have hHi : (H i).edges e = true := hT_sub i e hi
      have hany : (List.finRange k).any (fun j => (H j).edges e) = true :=
        List.any_eq_true.mpr ⟨i, mem_finRange i, hHi⟩
      rw [hany] at hnu; cases hnu

/-! ## Section 2: `setCard` Helpers, Parametric Minimal Counterexample, and `minCE_structure` -/

theorem setCard_eq_one_iff_bc {n : Nat} (A : Fin n → Bool) :
    setCard A = 1 ↔ ∃ s : Fin n, ∀ x : Fin n, A x = true ↔ x = s := by
  constructor
  · intro h1
    have ⟨s, hs⟩ := (setCard_pos_iff A).mp (by omega)
    refine ⟨s, fun x => ⟨fun hx => ?_, fun hxs => hxs ▸ hs⟩⟩
    apply Classical.byContradiction
    intro hne
    have h2 : 2 ≤ setCard A :=
      (setCard_ge_two_iff A).mpr ⟨s, x, fun heq => hne heq.symm, hs, hx⟩
    omega
  · intro ⟨s, hs⟩
    have hcongr : ∀ x : Fin n, A x = (x == s) := by
      intro x
      cases hAx : A x
      · cases hxs : (x == s)
        · rfl
        · exfalso
          have h1 := (hs x).mpr (beq_iff_eq.mp hxs)
          rw [hAx] at h1; cases h1
      · have heq := (hs x).mp hAx
        rw [heq, beq_self_eq_true]
    rw [setCard_congr hcongr, setCard_singleton]

theorem setCard_eq_two_iff_bc {n : Nat} (A : Fin n → Bool) :
    setCard A = 2 ↔
      ∃ s1 s2 : Fin n, s1 ≠ s2 ∧ ∀ x : Fin n, A x = true ↔ x = s1 ∨ x = s2 := by
  constructor
  · intro h2
    have ⟨s1, s2, hne, hs1, hs2⟩ := (setCard_ge_two_iff A).mp (by omega)
    refine ⟨s1, s2, hne, fun x => ⟨fun hx => ?_, fun hor => by
      cases hor with
      | inl h => exact h ▸ hs1
      | inr h => exact h ▸ hs2⟩⟩
    apply Classical.byContradiction
    intro hnot
    have hne1 : x ≠ s1 := fun h => hnot (Or.inl h)
    have hne2 : x ≠ s2 := fun h => hnot (Or.inr h)
    have hrem := countP_remove_two A (noDup_finRange n) (mem_finRange s1) (mem_finRange s2) hne
    rw [hs1, hs2] at hrem
    change (List.finRange n).countP (fun z => ((z != s1) && (z != s2)) && A z) + 1 + 1 =
      setCard A at hrem
    have hpos : 0 < (List.finRange n).countP (fun z => ((z != s1) && (z != s2)) && A z) :=
      (countP_pos_iff _ _).mpr ⟨x, mem_finRange x, by
        simp [bne_eq_true_of_ne hne1, bne_eq_true_of_ne hne2, hx]⟩
    omega
  · intro ⟨s1, s2, hne, hiff⟩
    have hs1 : A s1 = true := (hiff s1).mpr (Or.inl rfl)
    have hs2 : A s2 = true := (hiff s2).mpr (Or.inr rfl)
    have hrem := countP_remove_two A (noDup_finRange n) (mem_finRange s1) (mem_finRange s2) hne
    rw [hs1, hs2] at hrem
    have hzero : (List.finRange n).countP (fun z => ((z != s1) && (z != s2)) && A z) = 0 := by
      apply countP_eq_zero_of_false
      intro z
      cases hAz : A z
      · simp
      · cases (hiff z).mp hAz with
        | inl h1 => subst h1; simp
        | inr h2 => subst h2; simp
    change (List.finRange n).countP (fun z => ((z != s1) && (z != s2)) && A z) + 1 + 1 =
      setCard A at hrem
    omega

theorem setCard_inducedTerminals_bc {n : Nat} (U S : Fin n → Bool)
    (hsub : ∀ s : Fin n, S s = true → U s = true) :
    setCard (inducedTerminals U S) = setCard S := by
  unfold setCard inducedTerminals
  rw [countP_finRange_getElem S (vertsOf U)]
  unfold vertsOf
  apply countP_filter_of_imp S U
  intro x hUx
  cases hSx : S x
  · rfl
  · rw [hsub x hSx] at hUx; cases hUx

theorem setCard_deleteVertTerminals_bc {n : Nat} (w : Fin n) (S : Fin n → Bool)
    (hwS : S w = false) :
    setCard (deleteVertTerminals w S) = setCard S := by
  apply setCard_inducedTerminals_bc
  intro s hs
  exact bne_eq_true_of_ne (fun h => by rw [h, hwS] at hs; cases hs)

theorem setCard_contractTerminals_of_singleton_bc {n : Nat} (A S : Fin n → Bool)
    (h1 : setCard (setInter A S) = 1) :
    setCard (contractTerminals A S) = setCard S := by
  unfold setCard
  rw [countP_finRange_succ_last]
  have h1' : (List.finRange (outsideVerts A).length).countP
      (fun i => contractTerminals A S ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
      setCard (setDiff S A) := by
    have hcongr : (List.finRange (outsideVerts A).length).countP
        (fun i => contractTerminals A S ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
        (List.finRange (outsideVerts A).length).countP
        (fun i => S ((outsideVerts A)[i.val]'i.isLt)) := by
      apply countP_congr
      intro i _
      unfold contractTerminals
      simp [i.isLt]
    rw [hcongr, countP_finRange_getElem S (outsideVerts A)]
    unfold outsideVerts
    rw [countP_filter_and]
    unfold setCard setDiff
    apply countP_congr
    intro v _
    cases A v <;> cases S v <;> rfl
  have ⟨s, hs⟩ := (setCard_pos_iff (setInter A S)).mp (by omega)
  have ⟨hAs, hSs⟩ := Bool.and_eq_true_iff.mp hs
  have hvA : contractTerminals A S ⟨(outsideVerts A).length, Nat.lt_succ_self _⟩ = true := by
    change contractTerminals A S (contractVertex A) = true
    exact (contractTerminals_iff A S _).mpr ⟨s, contractProj_of_mem A hAs, hSs⟩
  have hinter_comm : setCard (setInter S A) = setCard (setInter A S) := by
    apply setCard_congr; intro v; unfold setInter; cases S v <;> cases A v <;> rfl
  have hadd := setCard_add_diff S A
  rw [h1', hvA]
  change setCard (setDiff S A) + 1 = setCard S
  omega

theorem setCard_contractTerminals_lt_bc {n : Nat} (A S : Fin n → Bool)
    (hA_S : 2 ≤ setCard (setInter A S)) :
    setCard (contractTerminals A S) < setCard S := by
  have h1 : setCard (contractTerminals A S) =
      (List.finRange (outsideVerts A).length).countP
        (fun i => contractTerminals A S ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
      b2n (contractTerminals A S ⟨(outsideVerts A).length, Nat.lt_succ_self _⟩) :=
    countP_finRange_succ_last (contractTerminals A S)
  have h2 : (List.finRange (outsideVerts A).length).countP
      (fun i => contractTerminals A S ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
      setCard (setInter (setCompl A) S) := by
    have hcongr : (List.finRange (outsideVerts A).length).countP
        (fun i => contractTerminals A S ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
        (List.finRange (outsideVerts A).length).countP
        (fun i => S ((outsideVerts A)[i.val]'i.isLt)) := by
      apply countP_congr
      intro i _
      unfold contractTerminals
      simp only [i.isLt, ↓reduceDIte]
    rw [hcongr, countP_finRange_getElem S (outsideVerts A)]
    unfold outsideVerts setCard
    rw [countP_filter_and]
    apply countP_congr
    intro v _
    simp [setInter, setCompl]
  have hsplit : setCard S = setCard (setInter A S) + setCard (setInter (setCompl A) S) := by
    have hdiff := setCard_add_diff S A
    have hcongr1 : setCard (setInter S A) = setCard (setInter A S) := by
      apply setCard_congr; intro v; simp [setInter, Bool.and_comm]
    have hcongr2 : setCard (setDiff S A) = setCard (setInter (setCompl A) S) := by
      apply setCard_congr; intro v; simp [setDiff, setInter, setCompl, Bool.and_comm]
    omega
  have hb : b2n (contractTerminals A S ⟨(outsideVerts A).length, Nat.lt_succ_self _⟩) ≤ 1 := by
    unfold b2n; cases contractTerminals A S ⟨(outsideVerts A).length, Nat.lt_succ_self _⟩ <;> simp
  omega

/-- Minimal counterexample to `HasTightUnusedSteinerPacking G S k L`,
    minimizing `(setCard S, n + m)` lexicographically. -/
structure IsMinCounterexampleBC (k L : Nat) {n m : Nat}
    (G : Multigraph n m) (S : Fin n → Bool) : Prop where
  nonempty : NonemptySet S
  conn : TermEdgeConnAtLeast G S L
  noPack : ¬ HasTightUnusedSteinerPacking G S k L
  ihS : ∀ (n' m' : Nat) (G' : Multigraph n' m') (S' : Fin n' → Bool),
    setCard S' < setCard S → NonemptySet S' → TermEdgeConnAtLeast G' S' L →
    HasTightUnusedSteinerPacking G' S' k L
  ihNM : ∀ (n' m' : Nat) (G' : Multigraph n' m') (S' : Fin n' → Bool),
    setCard S' = setCard S → n' + m' < n + m → NonemptySet S' → TermEdgeConnAtLeast G' S' L →
    HasTightUnusedSteinerPacking G' S' k L

/-- Structural invariants of a minimal counterexample (Lemma 2.1(1)–(2)). -/
structure MinCEStructure (k L : Nat) {n m : Nat}
    (G : Multigraph n m) (S : Fin n → Bool) : Prop where
  three_le_S : 3 ≤ setCard S
  loopless : ∀ e : Fin m, G.isLoop e = false
  connected : ∀ U : Fin n → Bool, NonemptySet U → NonemptySet (setCompl U) → 0 < G.cutSize U
  edgeCritical : EdgeCritical G S L
  deg3 : ∀ w : Fin n, S w = false → cutDeg G w = 3
  distNeighbors : ∀ w : Fin n, S w = false →
    ∀ e1 e2 : Fin m, ∀ x y : Fin n,
      e1 ≠ e2 → G.isLink e1 w x → G.isLink e2 w y → x ≠ y
  noTrivialTight : ∀ X : Fin n → Bool,
    setCard (setInter X S) = 1 → G.cutSize X = L → setCard X = 1

private theorem isIncident_of_isLink_bc {n m : Nat} {G : Multigraph n m}
    {e : Fin m} {x y : Fin n} (h : G.isLink e x y) : isIncident G x e = true := by
  unfold isIncident
  cases h with
  | inl h => rw [h.1, beq_self_eq_true]; rfl
  | inr h => rw [h.2, beq_self_eq_true]; simp

private theorem ne_of_isLink_loopless_bc {n m : Nat} {G : Multigraph n m}
    {e : Fin m} {x y : Fin n} (hloop : G.isLoop e = false) (h : G.isLink e x y) : x ≠ y := by
  intro heq
  subst heq
  unfold Multigraph.isLoop at hloop
  cases h with
  | inl h => rw [h.1, h.2, beq_self_eq_true] at hloop; cases hloop
  | inr h => rw [h.1, h.2, beq_self_eq_true] at hloop; cases hloop

/-! ### Base Cases (`|S| = 1`, `|S| = 2`) with `TightUnusedAt` -/

theorem tightPacking_of_setCard_eq_one {n m k L : Nat} (G : Multigraph n m) (S : Fin n → Bool)
    (hL : k - 2 ≤ L) (h1 : setCard S = 1) :
    HasTightUnusedSteinerPacking G S k L := by
  have ⟨s, hs⟩ := (setCard_eq_one_iff_bc S).mp h1
  refine ⟨fun _ => trivialTree G s, ?_, ?_, ?_⟩
  · intro _
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨⟨s, by simp [trivialTree]⟩, ?_⟩
      intro x y hx hy
      have hxs : x = s := by simp [trivialTree] at hx; exact hx
      have hys : y = s := by simp [trivialTree] at hy; exact hy
      subst hxs; subst hys
      exact ⟨Walk.nil hx⟩
    · intro x w _
      cases w with
      | nil _ => rfl
      | cons _ he _ _ => cases he
    · intro x hx
      have hxs : x = s := (hs x).mp hx
      subst hxs
      simp [trivialTree]
  · intro _ _ _ _ he; cases he
  · intro t ht hdeg
    have hcongr : (List.finRange m).countP
        (fun e => G.crosses (fun x => x == t) e &&
          !((List.finRange k).any (fun _ => (trivialTree G s).edges e))) =
        cutDeg G t := by
      unfold cutDeg Multigraph.cutSize
      apply countP_congr
      intro e _
      have hfalse : (List.finRange k).any (fun _ => (trivialTree G s).edges e) = false := by
        cases ha : (List.finRange k).any (fun _ => (trivialTree G s).edges e)
        · rfl
        · have ⟨_, _, htr⟩ := List.any_eq_true.mp ha
          cases htr
      simp [hfalse]
    rw [hcongr, hdeg]
    exact hL

private def walkSubgraphBC {n m : Nat} {G : Multigraph n m} {s1 s2 : Fin n}
    (w : Walk (fullSubgraph G) s1 s2) : Subgraph G where
  verts := fun x => w.vertList.any (fun v => v == x)
  edges := fun e => w.edgeList.any (fun e' => e' == e)
  u_mem := fun e he => by
    have ⟨e', he', heq⟩ := List.any_eq_true.mp he
    have heq' : e' = e := beq_iff_eq.mp heq
    subst heq'
    have ⟨hu, _⟩ := w.endpoints_mem_vertList he' (isLink_self G e')
    exact List.any_eq_true.mpr ⟨G.u e', hu, beq_self_eq_true _⟩
  v_mem := fun e he => by
    have ⟨e', he', heq⟩ := List.any_eq_true.mp he
    have heq' : e' = e := beq_iff_eq.mp heq
    subst heq'
    have ⟨_, hv⟩ := w.endpoints_mem_vertList he' (isLink_self G e')
    exact List.any_eq_true.mpr ⟨G.v e', hv, beq_self_eq_true _⟩

private theorem walk_vertList_reaches_end_bc {n m : Nat} {G : Multigraph n m} {H : Subgraph G} :
    ∀ {x y : Fin n} (w : Walk (fullSubgraph G) x y),
      (∀ z, z ∈ w.vertList → H.verts z = true) →
      (∀ e, e ∈ w.edgeList → H.edges e = true) →
      ∀ z, z ∈ w.vertList → Nonempty (Walk H z y)
  | x, _, .nil _, hV, _, z, hz => by
    cases hz with
    | head => exact ⟨.nil (hV x (List.Mem.head _))⟩
    | tail _ h => cases h
  | x, y, .cons e _ hlink rest, hV, hE, z, hz => by
    cases hz with
    | head =>
      have ⟨wrest⟩ := walk_vertList_reaches_end_bc rest
        (fun v hv => hV v (List.Mem.tail _ hv))
        (fun e' he' => hE e' (List.Mem.tail _ he'))
        _ rest.start_mem_vertList
      exact ⟨.cons e (hE e (List.Mem.head _)) hlink wrest⟩
    | tail _ hz' =>
      exact walk_vertList_reaches_end_bc rest
        (fun v hv => hV v (List.Mem.tail _ hv))
        (fun e' he' => hE e' (List.Mem.tail _ he'))
        z hz'

private theorem walkSubgraphBC_isConnected {n m : Nat} {G : Multigraph n m} {s1 s2 : Fin n}
    (w : Walk (fullSubgraph G) s1 s2) : (walkSubgraphBC w).IsConnected := by
  refine ⟨⟨s2, List.any_eq_true.mpr ⟨s2, w.end_mem_vertList, beq_self_eq_true _⟩⟩, ?_⟩
  intro x y hx hy
  have ⟨vx, hvx, hxeq⟩ := List.any_eq_true.mp hx
  have ⟨vy, hvy, hyeq⟩ := List.any_eq_true.mp hy
  have hx' : x ∈ w.vertList := beq_iff_eq.mp hxeq ▸ hvx
  have hy' : y ∈ w.vertList := beq_iff_eq.mp hyeq ▸ hvy
  have hV : ∀ z, z ∈ w.vertList → (walkSubgraphBC w).verts z = true :=
    fun z hz => List.any_eq_true.mpr ⟨z, hz, beq_self_eq_true _⟩
  have hE : ∀ e, e ∈ w.edgeList → (walkSubgraphBC w).edges e = true :=
    fun e he => List.any_eq_true.mpr ⟨e, he, beq_self_eq_true _⟩
  have ⟨wx⟩ := walk_vertList_reaches_end_bc w hV hE x hx'
  have ⟨wy⟩ := walk_vertList_reaches_end_bc w hV hE y hy'
  exact ⟨wx.append wy.reverse⟩

private theorem simple_walk_crosses_start_unique {n m : Nat} {G : Multigraph n m}
    {s1 s2 : Fin n} (hne : s1 ≠ s2) (w : Walk (fullSubgraph G) s1 s2)
    (hnd : NoDup w.vertList) :
    ∃ e0 : Fin m, ∀ e ∈ w.edgeList, G.crosses (fun x => x == s1) e = true → e = e0 := by
  cases w with
  | nil _ => exact absurd rfl hne
  | cons e0 _ _ rest =>
    refine ⟨e0, ?_⟩
    cases hnd with
    | cons hnot _ =>
      intro e he hcr
      cases he with
      | head => rfl
      | tail _ hmem =>
        exfalso
        have ⟨hu, hv⟩ := rest.endpoints_mem_vertList hmem (isLink_self G e)
        have hu_f : (G.u e == s1) = false :=
          beq_eq_false_of_ne (fun h => hnot (h ▸ hu))
        have hv_f : (G.v e == s1) = false :=
          beq_eq_false_of_ne (fun h => hnot (h ▸ hv))
        unfold Multigraph.crosses at hcr
        simp [hu_f, hv_f] at hcr

private theorem simple_walk_crosses_end_unique {n m : Nat} {G : Multigraph n m} :
    ∀ {x y : Fin n} (w : Walk (fullSubgraph G) x y),
      x ≠ y → NoDup w.vertList →
      ∃ e0 : Fin m, ∀ e ∈ w.edgeList, G.crosses (fun z => z == y) e = true → e = e0
  | _, _, .nil _, hne, _ => absurd rfl hne
  | x, y, .cons (y := y') e0 _ hlink rest, hne, hnd => by
    cases hnd with
    | cons _ hnd' =>
      by_cases hy' : y' = y
      · subst hy'
        refine ⟨e0, ?_⟩
        intro e he _
        cases he with
        | head => rfl
        | tail _ hmem =>
          exfalso
          cases rest with
          | nil _ => cases hmem
          | cons _ _ _ rest2 =>
            cases hnd' with
            | cons hnot2 _ => exact hnot2 rest2.end_mem_vertList
      · have ⟨e_last, hlast⟩ := simple_walk_crosses_end_unique rest hy' hnd'
        refine ⟨e_last, ?_⟩
        intro e he hcr
        cases he with
        | head =>
          exfalso
          rw [crosses_of_isLink hlink, beq_eq_false_of_ne hne, beq_eq_false_of_ne hy'] at hcr
          cases hcr
        | tail _ hmem => exact hlast e hmem hcr

theorem tightPacking_of_setCard_eq_two {n m k L : Nat} (G : Multigraph n m) (S : Fin n → Bool)
    (hk : 2 ≤ k) (hL : 2 * k - 2 ≤ L) (h2 : setCard S = 2) (hconn : TermEdgeConnAtLeast G S L) :
    HasTightUnusedSteinerPacking G S k L := by
  have hkL : k ≤ L := by omega
  have ⟨s1, s2, hne, hiff⟩ := (setCard_eq_two_iff_bc S).mp h2
  have hs1 : S s1 = true := (hiff s1).mpr (Or.inl rfl)
  have hs2 : S s2 = true := (hiff s2).mpr (Or.inr rfl)
  have hcut : ∀ X : Fin n → Bool, X s1 = true → X s2 = false → L ≤ G.cutSize X := by
    intro X hX1 hX2
    exact hconn X ⟨⟨s1, hs1, hX1⟩, ⟨s2, hs2, hX2⟩⟩
  have ⟨P, _, _, hdisj⟩ := menger_edge_disjoint_walks G s1 s2 hne L hcut
  let ws : Fin k → Walk (fullSubgraph G) s1 s2 := fun i =>
    (P ⟨i.val, Nat.lt_of_lt_of_le i.isLt hkL⟩).toSimple.1
  have hws_nd : ∀ i : Fin k, NoDup (ws i).vertList := fun i =>
    (P ⟨i.val, Nat.lt_of_lt_of_le i.isLt hkL⟩).toSimple.2.1
  have hws_sub : ∀ (i : Fin k) (e : Fin m), e ∈ (ws i).edgeList →
      e ∈ (P ⟨i.val, Nat.lt_of_lt_of_le i.isLt hkL⟩).edgeList := fun i =>
    (P ⟨i.val, Nat.lt_of_lt_of_le i.isLt hkL⟩).toSimple.2.2
  let H : Fin k → Subgraph G := fun i => walkSubgraphBC (ws i)
  apply tightPacking_of_edgeDisjoint_connected H
  · intro i; exact walkSubgraphBC_isConnected (ws i)
  · intro i s hs
    cases (hiff s).mp hs with
    | inl h =>
      subst s
      exact List.any_eq_true.mpr ⟨s1, (ws i).start_mem_vertList, beq_self_eq_true _⟩
    | inr h =>
      subst s
      exact List.any_eq_true.mpr ⟨s2, (ws i).end_mem_vertList, beq_self_eq_true _⟩
  · intro i j hij e hei
    cases hej : (H j).edges e
    · rfl
    · exfalso
      dsimp only [H, walkSubgraphBC] at hei hej
      have ⟨ei', hmemi, heqi⟩ := List.any_eq_true.mp hei
      have ⟨ej', hmemj, heqj⟩ := List.any_eq_true.mp hej
      have hi : e ∈ (P ⟨i.val, Nat.lt_of_lt_of_le i.isLt hkL⟩).edgeList :=
        hws_sub i e (beq_iff_eq.mp heqi ▸ hmemi)
      have hj : e ∈ (P ⟨j.val, Nat.lt_of_lt_of_le j.isLt hkL⟩).edgeList :=
        hws_sub j e (beq_iff_eq.mp heqj ▸ hmemj)
      have hij' : (⟨i.val, Nat.lt_of_lt_of_le i.isLt hkL⟩ : Fin L) ≠
          ⟨j.val, Nat.lt_of_lt_of_le j.isLt hkL⟩ := fun heq =>
        hij (Fin.ext (congrArg (fun z : Fin L => z.val) heq))
      exact hdisj _ _ hij' e hi hj
  · intro s hs hdeg
    have hle1 : ∀ i : Fin k,
        (List.finRange m).countP (fun e => G.crosses (fun x => x == s) e && (H i).edges e) ≤ 1 := by
      intro i
      have hex : ∃ e0 : Fin m, ∀ e ∈ (ws i).edgeList,
          G.crosses (fun x => x == s) e = true → e = e0 := by
        cases (hiff s).mp hs with
        | inl h => subst s; exact simple_walk_crosses_start_unique hne (ws i) (hws_nd i)
        | inr h => subst s; exact simple_walk_crosses_end_unique (ws i) hne (hws_nd i)
      have ⟨e0, he0⟩ := hex
      have hle' : (List.finRange m).countP (fun e => G.crosses (fun x => x == s) e && (H i).edges e) ≤
          (List.finRange m).countP (fun e => e == e0) := by
        apply countP_le_of_imp
        intro e he
        have ⟨hcr, hHi⟩ := Bool.and_eq_true_iff.mp he
        dsimp only [H, walkSubgraphBC] at hHi
        have ⟨e', hm', heq'⟩ := List.any_eq_true.mp hHi
        have hmem : e ∈ (ws i).edgeList := beq_iff_eq.mp heq' ▸ hm'
        rw [he0 e hmem hcr, beq_self_eq_true]
      rw [countP_finRange_beq] at hle'
      exact hle'
    have hused_le : (List.finRange m).countP (fun e =>
        G.crosses (fun x => x == s) e && (List.finRange k).any (fun i => (H i).edges e)) ≤ k := by
      rw [← listSum_b2n]
      have h1 : listSum (List.finRange m) (fun e =>
            b2n (G.crosses (fun x => x == s) e && (List.finRange k).any (fun i => (H i).edges e))) ≤
          listSum (List.finRange m) (fun e =>
            listSum (List.finRange k) (fun i => b2n (G.crosses (fun x => x == s) e && (H i).edges e))) := by
        apply listSum_le
        intro e _
        cases hcr : G.crosses (fun x => x == s) e
        · simp [b2n]
        · simp only [Bool.true_and]
          exact b2n_any_le_listSum (fun i => (H i).edges e) (List.finRange k)
      rw [listSum_swap] at h1
      have h2 : listSum (List.finRange k) (fun i =>
            listSum (List.finRange m) (fun e => b2n (G.crosses (fun x => x == s) e && (H i).edges e))) ≤
          listSum (List.finRange k) (fun _ => 1) := by
        apply listSum_le
        intro i _
        rw [listSum_b2n]
        exact hle1 i
      rw [listSum_const, length_finRange, Nat.mul_one] at h2
      omega
    have hsplit := countP_add_diff (G.crosses (fun x => x == s))
      (fun e => (List.finRange k).any (fun i => (H i).edges e)) (List.finRange m)
    change cutDeg G s = _ at hsplit
    omega

/-! ### `TightUnusedAt`-Preserving Lift Helpers -/

/-- General injective-embedding lift preserving `HasTightUnusedSteinerPacking`. -/
theorem tightPacking_lift_of_embedding {n' m' n m k L : Nat}
    {G' : Multigraph n' m'} {G : Multigraph n m}
    {S' : Fin n' → Bool} {S : Fin n → Bool}
    (vMap : Fin n' → Fin n) (eMap : Fin m' → Fin m)
    (hvInj : ∀ x1 x2, vMap x1 = vMap x2 → x1 = x2)
    (heInj : ∀ e1 e2, eMap e1 = eMap e2 → e1 = e2)
    (hlink : ∀ e' : Fin m', G.isLink (eMap e') (vMap (G'.u e')) (vMap (G'.v e')))
    (hS : ∀ s : Fin n, S s = true → ∃ s' : Fin n', vMap s' = s ∧ S' s' = true)
    (hdeg : ∀ s : Fin n, S s = true → cutDeg G s = L →
      ∃ s' : Fin n', vMap s' = s ∧ S' s' = true ∧ cutDeg G' s' = L)
    (hpack : HasTightUnusedSteinerPacking G' S' k L) :
    HasTightUnusedSteinerPacking G S k L := by
  have ⟨T', htrees, hdisj, hunused'⟩ := hpack
  let H : Fin k → Subgraph G := fun i => liftSubgraph vMap eMap hlink (T' i)
  apply tightPacking_of_edgeDisjoint_connected H
  · intro i
    have hconn := (htrees i).1
    refine ⟨?_, ?_⟩
    · have ⟨x', hx'⟩ := hconn.1
      exact ⟨vMap x', (liftSubgraph_verts_iff vMap eMap hlink (T' i) _).mpr ⟨x', rfl, hx'⟩⟩
    · intro x y hx hy
      have ⟨x', hx1, hx2⟩ := (liftSubgraph_verts_iff vMap eMap hlink (T' i) x).mp hx
      have ⟨y', hy1, hy2⟩ := (liftSubgraph_verts_iff vMap eMap hlink (T' i) y).mp hy
      have ⟨w'⟩ := hconn.2 x' y' hx2 hy2
      exact ⟨hx1 ▸ hy1 ▸ liftWalkEmbedding vMap eMap hlink w'⟩
  · intro i s hs
    have ⟨s', hs1, hs2⟩ := hS s hs
    exact (liftSubgraph_verts_iff vMap eMap hlink (T' i) s).mpr ⟨s', hs1, (htrees i).2.2 s' hs2⟩
  · intro i j hij e hei
    have ⟨e', he1, he2⟩ := (liftSubgraph_edges_iff vMap eMap hlink (T' i) e).mp hei
    cases hej : (H j).edges e
    · rfl
    · have ⟨e'', he1', he2'⟩ := (liftSubgraph_edges_iff vMap eMap hlink (T' j) e).mp hej
      have heq : e' = e'' := heInj e' e'' (he1.trans he1'.symm)
      subst heq
      have hfalse := hdisj i j hij e' he2
      rw [hfalse] at he2'; cases he2'
  · intro s hs hds
    have ⟨s', hvs, hs'S, hds'⟩ := hdeg s hs hds
    have hbase := hunused' s' hs'S hds'
    refine Nat.le_trans hbase ?_
    apply countP_le_of_inj_map (List.finRange m') (List.finRange m) _ _ eMap (noDup_finRange m')
    · intro e' _ _; exact mem_finRange (eMap e')
    · intro e' _ he'
      have ⟨hcr', hnu'⟩ := Bool.and_eq_true_iff.mp he'
      refine Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩
      · rw [crosses_of_isLink (hlink e')]
        have hv_beq : ∀ x' : Fin n', (vMap x' == s) = (x' == s') := by
          intro x'
          cases h1 : (x' == s')
          · exact beq_eq_false_of_ne (fun h => by
              have := hvInj x' s' (h.trans hvs.symm)
              rw [this, beq_self_eq_true] at h1; cases h1)
          · rw [beq_iff_eq.mp h1, hvs, beq_self_eq_true]
        rw [hv_beq, hv_beq]
        exact hcr'
      · cases ha : (List.finRange k).any (fun i => (H i).edges (eMap e'))
        · rfl
        · exfalso
          have ⟨i, _, hi⟩ := List.any_eq_true.mp ha
          have ⟨e'', heq'', hT'⟩ := (liftSubgraph_edges_iff vMap eMap hlink (T' i) (eMap e')).mp hi
          have heq : e'' = e' := heInj e'' e' heq''
          subst e''
          have hany : (List.finRange k).any (fun j => (T' j).edges e') = true :=
            List.any_eq_true.mpr ⟨i, mem_finRange i, hT'⟩
          rw [hany] at hnu'; cases hnu'
    · intro e1 _ e2 _ _ _ heq; exact heInj e1 e2 heq

/-- `splitOffDiff` lift preserving `HasTightUnusedSteinerPacking` (for `x ≠ y`, `S w = false`). -/
theorem splitOffDiff_tightPacking_lift {n m k L : Nat} (G : Multigraph n m)
    {w x y : Fin n} {e1 e2 : Fin m}
    (hne : e1 ≠ e2) (hxy : x ≠ y)
    (hl1 : G.isLink e1 w x) (hl2 : G.isLink e2 w y)
    (S : Fin n → Bool) (hwS : S w = false)
    (hpack : HasTightUnusedSteinerPacking (splitOffDiff G e1 e2 x y) S k L) :
    HasTightUnusedSteinerPacking G S k L := by
  have ⟨T', htrees, hdisj, hunused'⟩ := hpack
  let H : Fin k → Subgraph G := fun i => liftSplitOffSubgraph hl1 hl2 (T' i)
  have hnot12 : ∀ idx : Fin (keptEdges e1 e2).length,
      (keptEdges e1 e2)[idx.val]'idx.isLt ≠ e1 ∧ (keptEdges e1 e2)[idx.val]'idx.isLt ≠ e2 := by
    intro idx
    have hmem := getElem_mem_list (keptEdges e1 e2) idx.val idx.isLt
    have hpred := mem_filter_pred (p := fun e => (e != e1) && (e != e2)) hmem
    have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hpred
    exact ⟨fun heq => by simp [heq] at h1, fun heq => by simp [heq] at h2⟩
  apply tightPacking_of_edgeDisjoint_connected H
  · intro i
    have hconn := (htrees i).1
    refine ⟨?_, ?_⟩
    · have ⟨a, ha⟩ := hconn.1
      exact ⟨a, by simp [H, liftSplitOffSubgraph, ha]⟩
    · intro a b ha hb
      have hreach : ∀ v, (H i).verts v = true →
          ∃ v0, (T' i).verts v0 = true ∧ Nonempty (Walk (H i) v v0) := by
        intro v hv
        have hv' := hv
        dsimp only [H] at hv'; unfold liftSplitOffSubgraph at hv'
        cases Bool.or_eq_true_iff.mp hv' with
        | inl hTv => exact ⟨v, hTv, ⟨.nil hv⟩⟩
        | inr hwv =>
          have ⟨huse, hvw⟩ := Bool.and_eq_true_iff.mp hwv
          have hveq : v = w := beq_iff_eq.mp hvw
          subst v
          have hx_mem : (T' i).verts x = true := by
            have hu := (T' i).u_mem (splitOffNewEdge e1 e2) huse
            simpa [splitOffDiff, splitOffNewEdge, Nat.lt_irrefl] using hu
          have he1_mem : (H i).edges e1 = true := by simp [H, liftSplitOffSubgraph, huse]
          exact ⟨x, hx_mem, ⟨.cons e1 he1_mem hl1 (.nil (by simp [H, liftSplitOffSubgraph, hx_mem]))⟩⟩
      have ⟨a0, ha0, ⟨wa⟩⟩ := hreach a ha
      have ⟨b0, hb0, ⟨wb⟩⟩ := hreach b hb
      have ⟨wab⟩ := hconn.2 a0 b0 ha0 hb0
      exact ⟨wa.append ((liftSplitOffWalk hl1 hl2 wab).append wb.reverse)⟩
  · intro i s hs
    simp [H, liftSplitOffSubgraph, (htrees i).2.2 s hs]
  · intro i j hij e hei
    cases hej : (H j).edges e
    · rfl
    · exfalso
      dsimp only [H] at hei hej; unfold liftSplitOffSubgraph at hei hej
      cases Bool.or_eq_true_iff.mp hei with
      | inl hi_new =>
        have ⟨huse_i, h12_i⟩ := Bool.and_eq_true_iff.mp hi_new
        cases Bool.or_eq_true_iff.mp hej with
        | inl hj_new =>
          have ⟨huse_j, _⟩ := Bool.and_eq_true_iff.mp hj_new
          have := hdisj i j hij (splitOffNewEdge e1 e2) huse_i
          rw [this] at huse_j; cases huse_j
        | inr hj_old =>
          have ⟨idx, _, hidx⟩ := List.any_eq_true.mp hj_old
          have heq : (keptEdges e1 e2)[idx.val]'idx.isLt = e :=
            beq_iff_eq.mp (Bool.and_eq_true_iff.mp hidx).1
          cases Bool.or_eq_true_iff.mp h12_i with
          | inl h => exact (hnot12 idx).1 (heq.trans (beq_iff_eq.mp h))
          | inr h => exact (hnot12 idx).2 (heq.trans (beq_iff_eq.mp h))
      | inr hi_old =>
        have ⟨idx1, _, hidx1⟩ := List.any_eq_true.mp hi_old
        have ⟨heq1, hTi1⟩ := Bool.and_eq_true_iff.mp hidx1
        have h1 : (keptEdges e1 e2)[idx1.val]'idx1.isLt = e := beq_iff_eq.mp heq1
        cases Bool.or_eq_true_iff.mp hej with
        | inl hj_new =>
          have ⟨_, h12_j⟩ := Bool.and_eq_true_iff.mp hj_new
          cases Bool.or_eq_true_iff.mp h12_j with
          | inl h => exact (hnot12 idx1).1 (h1.trans (beq_iff_eq.mp h))
          | inr h => exact (hnot12 idx1).2 (h1.trans (beq_iff_eq.mp h))
        | inr hj_old =>
          have ⟨idx2, _, hidx2⟩ := List.any_eq_true.mp hj_old
          have ⟨heq2, hTj2⟩ := Bool.and_eq_true_iff.mp hidx2
          have h2 : (keptEdges e1 e2)[idx2.val]'idx2.isLt = e := beq_iff_eq.mp heq2
          have hidx_eq : idx1 = idx2 :=
            getElem_inj_of_noDup (noDup_filter _ (noDup_finRange m)) (h1.trans h2.symm)
          subst hidx_eq
          have := hdisj i j hij ⟨idx1.val, Nat.lt_succ_of_lt idx1.isLt⟩ hTi1
          rw [this] at hTj2; cases hTj2
  · intro s hs hdeg
    have hsw : (w == s) = false := beq_eq_false_of_ne (fun h => by rw [h, hs] at hwS; cases hwS)
    have hdeg' : cutDeg (splitOffDiff G e1 e2 x y) s = L := by
      unfold cutDeg
      rw [splitOffDiff_cutSize G hne hl1 hl2 (fun v => v == s) hsw]
      have hxyf : ((x == s) && (y == s)) = false := by
        cases hx : (x == s) <;> cases hy : (y == s)
        · rfl
        · rfl
        · rfl
        · exact absurd ((beq_iff_eq.mp hx).trans (beq_iff_eq.mp hy).symm) hxy
      rw [hxyf]
      exact hdeg
    have hbase := hunused' s hs hdeg'
    refine Nat.le_trans hbase ?_
    let φ : Fin ((keptEdges e1 e2).length + 1) → Fin m := fun idx =>
      if hlt : idx.val < (keptEdges e1 e2).length then (keptEdges e1 e2)[idx.val]'hlt
      else if s == x then e1 else e2
    apply countP_le_of_inj_map (List.finRange _) (List.finRange m) _ _ φ (noDup_finRange _)
    · intro idx _ _; exact mem_finRange (φ idx)
    · intro idx _ hidx
      have ⟨hcr, hnu⟩ := Bool.and_eq_true_iff.mp hidx
      refine Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩
      · dsimp only [φ]
        by_cases hlt : idx.val < (keptEdges e1 e2).length
        · simp only [hlt, ↓reduceDIte]
          simpa [Multigraph.crosses, splitOffDiff, hlt] using hcr
        · simp only [hlt, ↓reduceDIte]
          have hxyc : ((x == s) != (y == s)) = true := by
            simpa [Multigraph.crosses, splitOffDiff, hlt] using hcr
          cases hsx : (s == x)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hxs : (x == s) = false := by
              cases h1 : (x == s)
              · rfl
              · rw [beq_iff_eq.mp h1, beq_self_eq_true] at hsx; cases hsx
            have hys : (y == s) = true := by
              rw [hxs] at hxyc; cases h1 : (y == s) <;> simp_all
            rw [crosses_of_isLink hl2, hsw, hys]; rfl
          · simp only [↓reduceIte]
            have hxs : (x == s) = true := by rw [beq_iff_eq.mp hsx, beq_self_eq_true]
            rw [crosses_of_isLink hl1, hsw, hxs]; rfl
      · cases ha : (List.finRange k).any (fun c => (H c).edges (φ idx))
        · rfl
        · exfalso
          have ⟨c, _, hc⟩ := List.any_eq_true.mp ha
          dsimp only [φ, H] at hc; unfold liftSplitOffSubgraph at hc
          by_cases hlt : idx.val < (keptEdges e1 e2).length
          · simp only [hlt, ↓reduceDIte] at hc
            cases Bool.or_eq_true_iff.mp hc with
            | inl hnew =>
              have ⟨_, h12⟩ := Bool.and_eq_true_iff.mp hnew
              cases Bool.or_eq_true_iff.mp h12 with
              | inl h1 => exact (hnot12 ⟨idx.val, hlt⟩).1 (beq_iff_eq.mp h1)
              | inr h2 => exact (hnot12 ⟨idx.val, hlt⟩).2 (beq_iff_eq.mp h2)
            | inr hold =>
              have ⟨idx', _, hidx'⟩ := List.any_eq_true.mp hold
              have ⟨heq', hT'⟩ := Bool.and_eq_true_iff.mp hidx'
              have hieq : idx' = ⟨idx.val, hlt⟩ :=
                getElem_inj_of_noDup (noDup_filter _ (noDup_finRange m)) (beq_iff_eq.mp heq')
              have hidx_eq : (⟨idx'.val, Nat.lt_succ_of_lt idx'.isLt⟩ : Fin ((keptEdges e1 e2).length + 1)) = idx := by
                apply Fin.ext; simp [hieq]
              rw [hidx_eq] at hT'
              have hany : (List.finRange k).any (fun j => (T' j).edges idx) = true :=
                List.any_eq_true.mpr ⟨c, mem_finRange c, hT'⟩
              rw [hany] at hnu; cases hnu
          · simp only [hlt, ↓reduceDIte] at hc
            have hieq : idx = splitOffNewEdge e1 e2 := by
              apply Fin.ext; simp only [splitOffNewEdge]; have := idx.isLt; omega
            cases Bool.or_eq_true_iff.mp hc with
            | inl hnew =>
              have ⟨huse, _⟩ := Bool.and_eq_true_iff.mp hnew
              rw [← hieq] at huse
              have hany : (List.finRange k).any (fun j => (T' j).edges idx) = true :=
                List.any_eq_true.mpr ⟨c, mem_finRange c, huse⟩
              rw [hany] at hnu; cases hnu
            | inr hold =>
              have ⟨idx', _, hidx'⟩ := List.any_eq_true.mp hold
              have heq' := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hidx').1
              cases hsx : (s == x)
              · simp only [hsx, Bool.false_eq_true, ↓reduceIte] at heq'
                exact (hnot12 idx').2 heq'
              · simp only [hsx, ↓reduceIte] at heq'
                exact (hnot12 idx').1 heq'
    · intro i1 _ i2 _ _ _ hfeq
      dsimp only [φ] at hfeq
      by_cases h1 : i1.val < (keptEdges e1 e2).length
      · by_cases h2 : i2.val < (keptEdges e1 e2).length
        · simp only [h1, h2, ↓reduceDIte] at hfeq
          have hnd : NoDup (keptEdges e1 e2) := noDup_filter _ (noDup_finRange m)
          have hsub : (⟨i1.val, h1⟩ : Fin (keptEdges e1 e2).length) = ⟨i2.val, h2⟩ :=
            getElem_inj_of_noDup hnd hfeq
          exact Fin.ext (congrArg (fun z : Fin (keptEdges e1 e2).length => z.val) hsub)
        · exfalso
          simp only [h1, h2, ↓reduceDIte] at hfeq
          cases hsx : (s == x)
          · simp only [hsx, Bool.false_eq_true, ↓reduceIte] at hfeq
            exact (hnot12 ⟨i1.val, h1⟩).2 hfeq
          · simp only [hsx, ↓reduceIte] at hfeq
            exact (hnot12 ⟨i1.val, h1⟩).1 hfeq
      · by_cases h2 : i2.val < (keptEdges e1 e2).length
        · exfalso
          simp only [h1, h2, ↓reduceDIte] at hfeq
          cases hsx : (s == x)
          · simp only [hsx, Bool.false_eq_true, ↓reduceIte] at hfeq
            exact (hnot12 ⟨i2.val, h2⟩).2 hfeq.symm
          · simp only [hsx, ↓reduceIte] at hfeq
            exact (hnot12 ⟨i2.val, h2⟩).1 hfeq.symm
        · apply Fin.ext; have := i1.isLt; have := i2.isLt; omega

/-- `deleteVertAddEdge` lift preserving `HasTightUnusedSteinerPacking`. -/
theorem deleteVertAddEdge_tightPacking_lift {n m k L : Nat} (G : Multigraph n m)
    {w x y : Fin n} (hxw : x ≠ w) (hyw : y ≠ w) (_hxy : x ≠ y)
    {e1 e2 : Fin m} (hl1 : G.isLink e1 w x) (hl2 : G.isLink e2 w y)
    (S : Fin n → Bool) (hwS : S w = false)
    (hdeg_inv : ∀ s : Fin n, ∀ hs : S s = true, cutDeg G s = L →
      cutDeg (deleteVertAddEdge G w x y hxw hyw)
        (findFin (vertsOf (fun v => v != w)) s
          (mem_vertsOf_ne (fun h => by rw [h, hwS] at hs; cases hs))) = L)
    (hpack : HasTightUnusedSteinerPacking
      (deleteVertAddEdge G w x y hxw hyw) (deleteVertTerminals w S) k L) :
    HasTightUnusedSteinerPacking G S k L := by
  have ⟨T', htrees, hdisj, hunused'⟩ := hpack
  let G' := deleteVertAddEdge G w x y hxw hyw
  let H : Fin k → Subgraph G := fun i => liftDeleteVertAddSubgraph hxw hyw hl1 hl2 (T' i)
  have hnot12 : ∀ idx : Fin (edgesIn G (fun v => v != w)).length,
      (edgesIn G (fun v => v != w))[idx.val]'idx.isLt ≠ e1 ∧
      (edgesIn G (fun v => v != w))[idx.val]'idx.isLt ≠ e2 := by
    intro idx
    have hmem := getElem_mem_list (edgesIn G (fun v => v != w)) idx.val idx.isLt
    have hpred := mem_filter_pred (p := fun e => (G.u e != w) && (G.v e != w)) hmem
    have ⟨hu, hv⟩ := Bool.and_eq_true_iff.mp hpred
    constructor
    · intro heq; rw [heq] at hu hv
      cases hl1 with
      | inl h => rw [h.1] at hu; simp at hu
      | inr h => rw [h.2] at hv; simp at hv
    · intro heq; rw [heq] at hu hv
      cases hl2 with
      | inl h => rw [h.1] at hu; simp at hu
      | inr h => rw [h.2] at hv; simp at hv
  apply tightPacking_of_edgeDisjoint_connected H
  · intro i
    have hconn := (htrees i).1
    refine ⟨?_, ?_⟩
    · have ⟨a', ha'⟩ := hconn.1
      refine ⟨(vertsOf (fun v => v != w))[a'.val]'a'.isLt, ?_⟩
      dsimp only [H]; unfold liftDeleteVertAddSubgraph
      apply Bool.or_eq_true_iff.mpr; left
      exact List.any_eq_true.mpr ⟨a', mem_finRange a', by simp [ha']⟩
    · intro a b ha hb
      have hreach : ∀ v, (H i).verts v = true →
          ∃ v' : Fin (vertsOf (fun z => z != w)).length, (T' i).verts v' = true ∧
            Nonempty (Walk (H i) v ((vertsOf (fun z => z != w))[v'.val]'v'.isLt)) := by
        intro v hv
        have hv' := hv
        dsimp only [H] at hv'; unfold liftDeleteVertAddSubgraph at hv'
        cases Bool.or_eq_true_iff.mp hv' with
        | inl hU =>
          have ⟨v', _, hv''⟩ := List.any_eq_true.mp hU
          have ⟨hveq, hTv'⟩ := Bool.and_eq_true_iff.mp hv''
          have h1 : (vertsOf (fun z => z != w))[v'.val]'v'.isLt = v := beq_iff_eq.mp hveq
          exact ⟨v', hTv', ⟨h1.symm ▸ .nil hv⟩⟩
        | inr hwv =>
          have ⟨huse, hvw⟩ := Bool.and_eq_true_iff.mp hwv
          have hveq : v = w := beq_iff_eq.mp hvw
          subst v
          have hu := (T' i).u_mem (deleteVertAddNewEdge G w) huse
          simp only [deleteVertAddEdge, deleteVertAddNewEdge, Nat.lt_irrefl, ↓reduceDIte] at hu
          let x' := findFin (vertsOf (fun z => z != w)) x (mem_vertsOf_ne hxw)
          have hx_eq : (vertsOf (fun z => z != w))[x'.val]'x'.isLt = x := getElem_findFin _ _ _
          have he1_mem : (H i).edges e1 = true := by simp [H, liftDeleteVertAddSubgraph, huse]
          have hx_in : (H i).verts x = true := by
            dsimp only [H]; unfold liftDeleteVertAddSubgraph
            apply Bool.or_eq_true_iff.mpr; left
            exact List.any_eq_true.mpr ⟨x', mem_finRange x', by simp [hx_eq]; exact hu⟩
          exact ⟨x', hu, ⟨hx_eq.symm ▸ .cons e1 he1_mem hl1 (.nil hx_in)⟩⟩
      have ⟨a', ha', ⟨wa⟩⟩ := hreach a ha
      have ⟨b', hb', ⟨wb⟩⟩ := hreach b hb
      have ⟨wab⟩ := hconn.2 a' b' ha' hb'
      exact ⟨wa.append ((liftDeleteVertAddWalk hxw hyw hl1 hl2 wab).append wb.reverse)⟩
  · intro i s hs
    have hsw : s ≠ w := fun h => by rw [h, hwS] at hs; cases hs
    have hmem : s ∈ vertsOf (fun v => v != w) := mem_vertsOf_ne hsw
    let s' := findFin (vertsOf (fun v => v != w)) s hmem
    have hs'_term : deleteVertTerminals w S s' = true := by
      unfold deleteVertTerminals inducedTerminals; rw [getElem_findFin]; exact hs
    have hs'_mem := (htrees i).2.2 s' hs'_term
    dsimp only [H]; unfold liftDeleteVertAddSubgraph
    apply Bool.or_eq_true_iff.mpr; left
    exact List.any_eq_true.mpr ⟨s', mem_finRange s', by simp [s', getElem_findFin, hs'_mem]⟩
  · intro i j hij e hei
    cases hej : (H j).edges e
    · rfl
    · exfalso
      dsimp only [H] at hei hej; unfold liftDeleteVertAddSubgraph at hei hej
      cases Bool.or_eq_true_iff.mp hei with
      | inl hi_new =>
        have ⟨huse_i, h12_i⟩ := Bool.and_eq_true_iff.mp hi_new
        cases Bool.or_eq_true_iff.mp hej with
        | inl hj_new =>
          have ⟨huse_j, _⟩ := Bool.and_eq_true_iff.mp hj_new
          have := hdisj i j hij (deleteVertAddNewEdge G w) huse_i
          rw [this] at huse_j; cases huse_j
        | inr hj_old =>
          have ⟨idx, _, hidx⟩ := List.any_eq_true.mp hj_old
          have heq : (edgesIn G (fun v => v != w))[idx.val]'idx.isLt = e :=
            beq_iff_eq.mp (Bool.and_eq_true_iff.mp hidx).1
          cases Bool.or_eq_true_iff.mp h12_i with
          | inl h => exact (hnot12 idx).1 (heq.trans (beq_iff_eq.mp h))
          | inr h => exact (hnot12 idx).2 (heq.trans (beq_iff_eq.mp h))
      | inr hi_old =>
        have ⟨idx1, _, hidx1⟩ := List.any_eq_true.mp hi_old
        have ⟨heq1, hTi1⟩ := Bool.and_eq_true_iff.mp hidx1
        have h1 : (edgesIn G (fun v => v != w))[idx1.val]'idx1.isLt = e := beq_iff_eq.mp heq1
        cases Bool.or_eq_true_iff.mp hej with
        | inl hj_new =>
          have ⟨_, h12_j⟩ := Bool.and_eq_true_iff.mp hj_new
          cases Bool.or_eq_true_iff.mp h12_j with
          | inl h => exact (hnot12 idx1).1 (h1.trans (beq_iff_eq.mp h))
          | inr h => exact (hnot12 idx1).2 (h1.trans (beq_iff_eq.mp h))
        | inr hj_old =>
          have ⟨idx2, _, hidx2⟩ := List.any_eq_true.mp hj_old
          have ⟨heq2, hTj2⟩ := Bool.and_eq_true_iff.mp hidx2
          have h2 : (edgesIn G (fun v => v != w))[idx2.val]'idx2.isLt = e := beq_iff_eq.mp heq2
          have hidx_eq : idx1 = idx2 :=
            getElem_inj_of_noDup (noDup_filter _ (noDup_finRange m)) (h1.trans h2.symm)
          subst hidx_eq
          have := hdisj i j hij ⟨idx1.val, Nat.lt_succ_of_lt idx1.isLt⟩ hTi1
          rw [this] at hTj2; cases hTj2
  · intro s hs hdeg
    have hsw : s ≠ w := fun h => by rw [h, hwS] at hs; cases hs
    have hsw_b : (w == s) = false := beq_eq_false_of_ne hsw.symm
    let s' := findFin (vertsOf (fun v => v != w)) s (mem_vertsOf_ne hsw)
    have hs'_term : deleteVertTerminals w S s' = true := by
      unfold deleteVertTerminals inducedTerminals; rw [getElem_findFin]; exact hs
    have hdeg' : cutDeg G' s' = L := hdeg_inv s hs hdeg
    have hbase := hunused' s' hs'_term hdeg'
    refine Nat.le_trans hbase ?_
    let φ : Fin ((edgesIn G (fun v => v != w)).length + 1) → Fin m := fun idx =>
      if hlt : idx.val < (edgesIn G (fun v => v != w)).length then
        (edgesIn G (fun v => v != w))[idx.val]'hlt
      else if s == x then e1 else e2
    have hfind_beq : ∀ (v : Fin n) (hv : v ∈ vertsOf (fun z => z != w)),
        (findFin (vertsOf (fun z => z != w)) v hv == s') = (v == s) := by
      intro v hv
      cases h1 : (v == s)
      · exact beq_eq_false_of_ne (fun h => by
          have hval := congrArg (fun j : Fin (vertsOf (fun z => z != w)).length =>
            (vertsOf (fun z => z != w))[j.val]'j.isLt) h
          rw [getElem_findFin, getElem_findFin] at hval
          rw [hval, beq_self_eq_true] at h1; cases h1)
      · have hvs : v = s := beq_iff_eq.mp h1
        subst v
        have heq : findFin (vertsOf (fun z => z != w)) s hv = s' :=
          getElem_inj_of_noDup (noDup_vertsOf _) (by simp only [s', getElem_findFin])
        rw [heq, beq_self_eq_true]
    apply countP_le_of_inj_map (List.finRange _) (List.finRange m) _ _ φ (noDup_finRange _)
    · intro idx _ _; exact mem_finRange (φ idx)
    · intro idx _ hidx
      have ⟨hcr, hnu⟩ := Bool.and_eq_true_iff.mp hidx
      refine Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩
      · dsimp only [φ]
        by_cases hlt : idx.val < (edgesIn G (fun v => v != w)).length
        · simp only [hlt, ↓reduceDIte]
          have hcr' : ((findFin (vertsOf (fun z => z != w))
              (G.u ((edgesIn G (fun v => v != w))[idx.val]'hlt))
              (u_mem_vertsOf_of_edgesIn G _ ⟨idx.val, hlt⟩) == s') !=
            (findFin (vertsOf (fun z => z != w))
              (G.v ((edgesIn G (fun v => v != w))[idx.val]'hlt))
              (v_mem_vertsOf_of_edgesIn G _ ⟨idx.val, hlt⟩) == s')) = true := by
            simpa [G', Multigraph.crosses, deleteVertAddEdge, deleteVert, inducedSubgraph, hlt] using hcr
          rw [hfind_beq, hfind_beq] at hcr'
          exact hcr'
        · simp only [hlt, ↓reduceDIte]
          have hxyc : ((findFin (vertsOf (fun z => z != w)) x (mem_vertsOf_ne hxw) == s') !=
              (findFin (vertsOf (fun z => z != w)) y (mem_vertsOf_ne hyw) == s')) = true := by
            simpa [G', Multigraph.crosses, deleteVertAddEdge, hlt] using hcr
          rw [hfind_beq, hfind_beq] at hxyc
          cases hsx : (s == x)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hxs : (x == s) = false := by
              cases h1 : (x == s)
              · rfl
              · rw [beq_iff_eq.mp h1, beq_self_eq_true] at hsx; cases hsx
            have hys : (y == s) = true := by
              rw [hxs] at hxyc; cases h1 : (y == s) <;> simp_all
            rw [crosses_of_isLink hl2, hsw_b, hys]; rfl
          · simp only [↓reduceIte]
            have hxs : (x == s) = true := by rw [beq_iff_eq.mp hsx, beq_self_eq_true]
            rw [crosses_of_isLink hl1, hsw_b, hxs]; rfl
      · cases ha : (List.finRange k).any (fun c => (H c).edges (φ idx))
        · rfl
        · exfalso
          have ⟨c, _, hc⟩ := List.any_eq_true.mp ha
          dsimp only [φ, H] at hc
          unfold liftDeleteVertAddSubgraph at hc
          by_cases hlt : idx.val < (edgesIn G (fun v => v != w)).length
          · simp only [hlt, ↓reduceDIte] at hc
            cases Bool.or_eq_true_iff.mp hc with
            | inl hnew =>
              have ⟨_, h12⟩ := Bool.and_eq_true_iff.mp hnew
              cases Bool.or_eq_true_iff.mp h12 with
              | inl h1 => exact (hnot12 ⟨idx.val, hlt⟩).1 (beq_iff_eq.mp h1)
              | inr h2 => exact (hnot12 ⟨idx.val, hlt⟩).2 (beq_iff_eq.mp h2)
            | inr hold =>
              have ⟨idx', _, hidx'⟩ := List.any_eq_true.mp hold
              have ⟨heq', hT'⟩ := Bool.and_eq_true_iff.mp hidx'
              have hieq : idx' = ⟨idx.val, hlt⟩ :=
                getElem_inj_of_noDup (noDup_filter _ (noDup_finRange m)) (beq_iff_eq.mp heq')
              have hidx_eq : (⟨idx'.val, Nat.lt_succ_of_lt idx'.isLt⟩ :
                  Fin ((edgesIn G (fun v => v != w)).length + 1)) = idx := by
                apply Fin.ext; simp [hieq]
              rw [hidx_eq] at hT'
              have hany : (List.finRange k).any (fun j => (T' j).edges idx) = true :=
                List.any_eq_true.mpr ⟨c, mem_finRange c, hT'⟩
              rw [hany] at hnu; cases hnu
          · simp only [hlt, ↓reduceDIte] at hc
            have hieq : idx = deleteVertAddNewEdge G w := by
              apply Fin.ext; simp only [deleteVertAddNewEdge]; have := idx.isLt; omega
            cases Bool.or_eq_true_iff.mp hc with
            | inl hnew =>
              have ⟨huse, _⟩ := Bool.and_eq_true_iff.mp hnew
              rw [← hieq] at huse
              have hany : (List.finRange k).any (fun j => (T' j).edges idx) = true :=
                List.any_eq_true.mpr ⟨c, mem_finRange c, huse⟩
              rw [hany] at hnu; cases hnu
            | inr hold =>
              have ⟨idx', _, hidx'⟩ := List.any_eq_true.mp hold
              have heq' := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hidx').1
              cases hsx : (s == x)
              · simp only [hsx, Bool.false_eq_true, ↓reduceIte] at heq'
                exact (hnot12 idx').2 heq'
              · simp only [hsx, ↓reduceIte] at heq'
                exact (hnot12 idx').1 heq'
    · intro i1 _ i2 _ _ _ hfeq
      dsimp only [φ] at hfeq
      by_cases h1 : i1.val < (edgesIn G (fun v => v != w)).length
      · by_cases h2 : i2.val < (edgesIn G (fun v => v != w)).length
        · simp only [h1, h2, ↓reduceDIte] at hfeq
          have hnd : NoDup (edgesIn G (fun v => v != w)) := noDup_filter _ (noDup_finRange m)
          have hsub : (⟨i1.val, h1⟩ : Fin (edgesIn G (fun v => v != w)).length) = ⟨i2.val, h2⟩ :=
            getElem_inj_of_noDup hnd hfeq
          exact Fin.ext (congrArg (fun z : Fin (edgesIn G (fun v => v != w)).length => z.val) hsub)
        · exfalso
          simp only [h1, h2, ↓reduceDIte] at hfeq
          cases hsx : (s == x)
          · simp only [hsx, Bool.false_eq_true, ↓reduceIte] at hfeq
            exact (hnot12 ⟨i1.val, h1⟩).2 hfeq
          · simp only [hsx, ↓reduceIte] at hfeq
            exact (hnot12 ⟨i1.val, h1⟩).1 hfeq
      · by_cases h2 : i2.val < (edgesIn G (fun v => v != w)).length
        · exfalso
          simp only [h1, h2, ↓reduceDIte] at hfeq
          cases hsx : (s == x)
          · simp only [hsx, Bool.false_eq_true, ↓reduceIte] at hfeq
            exact (hnot12 ⟨i2.val, h2⟩).2 hfeq.symm
          · simp only [hsx, ↓reduceIte] at hfeq
            exact (hnot12 ⟨i2.val, h2⟩).1 hfeq.symm
        · apply Fin.ext; have := i1.isLt; have := i2.isLt; omega

/-! ### Minimal Counterexample Reductions (`minCE_structure`) -/

private theorem minCE_three_le_S_bc {k L n m : Nat} {G : Multigraph n m} {S : Fin n → Bool}
    (hk : 2 ≤ k) (hL : 2 * k - 2 ≤ L) (h : IsMinCounterexampleBC k L G S) : 3 ≤ setCard S := by
  have hpos : 0 < setCard S := (setCard_pos_iff S).mpr h.nonempty
  by_cases h1 : setCard S = 1
  · exact absurd (tightPacking_of_setCard_eq_one G S (by omega) h1) h.noPack
  · by_cases h2 : setCard S = 2
    · exact absurd (tightPacking_of_setCard_eq_two G S hk hL h2 h.conn) h.noPack
    · omega

private theorem minCE_loopless_bc {k L n m : Nat} {G : Multigraph n m} {S : Fin n → Bool}
    (h : IsMinCounterexampleBC k L G S) : ∀ e : Fin m, G.isLoop e = false := by
  intro e
  cases hl : G.isLoop e
  · rfl
  · exfalso
    have hlt := deleteLoops_edges_lt G ⟨e, hl⟩
    have hconn' : TermEdgeConnAtLeast (deleteLoops G) S L :=
      (loop_cut_invariant G S L).mpr h.conn
    have hpack' := h.ihNM n (nonLoopIds G).length (deleteLoops G) S rfl (by omega) h.nonempty hconn'
    exact h.noPack (tightPacking_lift_of_embedding (G' := deleteLoops G) id
      (fun i => (nonLoopIds G)[i.val]'i.isLt)
      (fun _ _ heq => heq)
      (fun _ _ heq => getElem_inj_of_noDup (noDup_filter _ (noDup_finRange m)) heq)
      (fun _ => isLink_self G _)
      (fun s hs => ⟨s, rfl, hs⟩)
      (fun s hs hds => ⟨s, rfl, hs, by unfold cutDeg; rw [loop_cut_size_invariant]; exact hds⟩)
      hpack')

private theorem minCE_connected_bc {k L n m : Nat} {G : Multigraph n m} {S : Fin n → Bool}
    (hL1 : 1 ≤ L) (h : IsMinCounterexampleBC k L G S) :
    ∀ U : Fin n → Bool, NonemptySet U → NonemptySet (setCompl U) → 0 < G.cutSize U := by
  intro U hU hUc
  apply Classical.byContradiction
  intro hnot
  have hzero : G.cutSize U = 0 := by omega
  have habs : ∀ W : Fin n → Bool, G.cutSize W = 0 →
      (∀ s : Fin n, S s = true → W s = true) →
      (∃ v : Fin n, W v = false) → False := by
    intro W hW0 hsub hproper
    have hlt_sz := (inducedSubgraph_size_lt G W hproper).2
    have hpack' := h.ihNM _ _ (inducedSubgraph G W) (inducedTerminals W S)
      (setCard_inducedTerminals_bc W S hsub) hlt_sz
      (inducedSubgraph_nonempty h.nonempty hsub)
      (component_cut_invariant G W S L hW0 hsub h.conn)
    refine h.noPack (tightPacking_lift_of_embedding (G' := inducedSubgraph G W)
      (fun i => (vertsOf W)[i.val]'i.isLt)
      (fun j => (edgesIn G W)[j.val]'j.isLt)
      (fun _ _ heq => getElem_inj_of_noDup (noDup_vertsOf W) heq)
      (fun _ _ heq => getElem_inj_of_noDup (noDup_filter _ (noDup_finRange m)) heq)
      (fun e' => by unfold inducedSubgraph; dsimp only; rw [getElem_findFin, getElem_findFin]; exact isLink_self G _)
      (fun s hs => by
        have hm := (mem_vertsOf_iff W s).mpr (hsub s hs)
        exact ⟨findFin (vertsOf W) s hm, getElem_findFin _ _ _, by unfold inducedTerminals; rw [getElem_findFin]; exact hs⟩)
      (fun s hs hds => by
        have hm := (mem_vertsOf_iff W s).mpr (hsub s hs)
        let s' := findFin (vertsOf W) s hm
        refine ⟨s', getElem_findFin _ _ _, by unfold inducedTerminals; rw [getElem_findFin]; exact hs, ?_⟩
        unfold cutDeg
        rw [inducedSubgraph_cutSize_of_component G W hW0 (fun x => x == s') false]
        rw [← hds]
        apply cutSize_congr
        intro v
        unfold extendInducedCut
        by_cases hv : v ∈ vertsOf W
        · simp only [hv, ↓reduceDIte]
          cases hvs : (v == s)
          · exact beq_eq_false_of_ne (fun h => by
              have hval := congrArg (fun j : Fin (vertsOf W).length => (vertsOf W)[j.val]'j.isLt) h
              rw [getElem_findFin, getElem_findFin] at hval
              rw [hval, beq_self_eq_true] at hvs; cases hvs)
          · have heq : findFin (vertsOf W) v hv = s' :=
              getElem_inj_of_noDup (noDup_vertsOf W) (by rw [getElem_findFin, getElem_findFin, beq_iff_eq.mp hvs])
            rw [heq, beq_self_eq_true]
        · simp only [hv, ↓reduceDIte]
          exact (beq_eq_false_of_ne (fun (h : v = s) => hv (h ▸ hm))).symm)
      hpack')
  cases cutSize_zero_terminals_side hL1 h.conn hzero with
  | inl hsub =>
    have ⟨v, hv⟩ := hUc
    exact habs U hzero hsub ⟨v, by unfold setCompl at hv; cases h1 : U v <;> simp_all⟩
  | inr hsub =>
    have ⟨v, hv⟩ := hU
    exact habs (setCompl U) (by rw [cutSize_compl]; exact hzero)
      (fun s hs => by simp [setCompl, hsub s hs])
      ⟨v, by simp [setCompl, hv]⟩

private theorem minCE_edgeCritical_bc {k L n m : Nat} {G : Multigraph n m} {S : Fin n → Bool}
    (hk : 2 ≤ k) (hL : 2 * k - 2 ≤ L) (h : IsMinCounterexampleBC k L G S) : EdgeCritical G S L := by
  have hS3 := minCE_three_le_S_bc hk hL h
  intro e
  apply Classical.byContradiction
  intro hno
  have hconn' : TermEdgeConnAtLeast (deleteEdge G e) S L := by
    intro X hX
    have hge := h.conn X hX
    have hadd := deleteEdge_cutSize_add G e X
    cases hc : G.crosses X e
    · rw [hc] at hadd; unfold b2n at hadd; simp at hadd; omega
    · by_cases hLeq : G.cutSize X = L
      · exact absurd ⟨X, hX, hc, hLeq⟩ hno
      · rw [hc] at hadd; unfold b2n at hadd; simp at hadd; omega
  have hlt := deleteEdge_edges_lt e
  have hpack' := h.ihNM n (remainingEdges e).length (deleteEdge G e) S rfl (by omega) h.nonempty hconn'
  refine h.noPack (tightPacking_lift_of_embedding (G' := deleteEdge G e) id
    (fun i => (remainingEdges e)[i.val]'i.isLt)
    (fun _ _ heq => heq)
    (fun _ _ heq => getElem_inj_of_noDup (noDup_filter _ (noDup_finRange m)) heq)
    (fun _ => isLink_self G _)
    (fun s hs => ⟨s, rfl, hs⟩)
    (fun s hs hds => by
      refine ⟨s, rfl, hs, ?_⟩
      have hterm : IsTerminalCut S (fun x => x == s) := by
        have ⟨s1, s2, hne, hs1, hs2⟩ := (setCard_ge_two_iff S).mp (by omega)
        by_cases h1 : s1 = s
        · exact ⟨⟨s, hs, beq_self_eq_true s⟩, ⟨s2, hs2, beq_eq_false_of_ne (fun h => hne (h1.trans h.symm))⟩⟩
        · exact ⟨⟨s, hs, beq_self_eq_true s⟩, ⟨s1, hs1, beq_eq_false_of_ne h1⟩⟩
      have hnc : G.crosses (fun x => x == s) e = false := by
        cases hc : G.crosses (fun x => x == s) e
        · rfl
        · exact absurd ⟨fun x => x == s, hterm, hc, hds⟩ hno
      have hadd := deleteEdge_cutSize_add G e (fun x => x == s)
      rw [hnc] at hadd; unfold b2n at hadd; unfold cutDeg at hds ⊢; simp at hadd; omega)
    hpack')

private theorem minCE_absurd_single_neighbor_bc {k L n m : Nat} {G : Multigraph n m}
    {S : Fin n → Bool} (hk : 2 ≤ k) (hL : 2 * k - 2 ≤ L) (h : IsMinCounterexampleBC k L G S)
    {w x : Fin n} (hwS : S w = false) (hxw : x ≠ w)
    (hnb : ∀ e : Fin m, isIncident G w e = true → G.isLoop e = false → G.isLink e w x) :
    False := by
  have hS3 := minCE_three_le_S_bc hk hL h
  have hloop := minCE_loopless_bc h
  have hconn' := deleteVert_termEdgeConn_of_single_neighbor G S L hwS hxw hnb h.conn
  have hpack' := h.ihNM _ _ (deleteVert G w) (deleteVertTerminals w S)
    (setCard_deleteVertTerminals_bc w S hwS)
    (deleteVert_size_lt G w).2
    (deleteVert_nonempty h.nonempty hwS)
    hconn'
  refine h.noPack (tightPacking_lift_of_embedding (G' := deleteVert G w)
    (fun i => (vertsOf (fun v => v != w))[i.val]'i.isLt)
    (fun j => (edgesIn G (fun v => v != w))[j.val]'j.isLt)
    (fun _ _ heq => getElem_inj_of_noDup (noDup_vertsOf _) heq)
    (fun _ _ heq => getElem_inj_of_noDup (noDup_filter _ (noDup_finRange m)) heq)
    (fun e' => by unfold deleteVert inducedSubgraph; dsimp only; rw [getElem_findFin, getElem_findFin]; exact isLink_self G _)
    (fun s hs => by
      have hsw : s ≠ w := fun h => by rw [h, hwS] at hs; cases hs
      have hm := mem_vertsOf_ne hsw
      exact ⟨findFin _ s hm, getElem_findFin _ _ _, by unfold deleteVertTerminals inducedTerminals; rw [getElem_findFin]; exact hs⟩)
    (fun s hs hds => by
      have hsw : s ≠ w := fun h => by rw [h, hwS] at hs; cases hs
      have hm := mem_vertsOf_ne hsw
      let s' := findFin (vertsOf (fun v => v != w)) s hm
      refine ⟨s', getElem_findFin _ _ _, by unfold deleteVertTerminals inducedTerminals; rw [getElem_findFin]; exact hs, ?_⟩
      unfold cutDeg
      rw [deleteVert_cutSize_of_single_neighbor G hxw hnb (fun v' => v' == s')]
      have hx_mem := mem_vertsOf_ne hxw
      by_cases hsx : s = x
      · subst s
        -- `X = {x, w}`; every non-loop incident edge at `w` links `w` to `x`, so `G.cutSize X + cutDeg G w = L`.
        let X : Fin n → Bool := extendInducedCut (fun v => v != w) (fun v' => v' == s')
          ((findFin (vertsOf (fun v => v != w)) x hx_mem) == s')
        have hXeq : ∀ v : Fin n, X v = ((v == x) || (v == w)) := by
          intro v
          dsimp only [X]; unfold extendInducedCut
          by_cases hv : v ∈ vertsOf (fun z => z != w)
          · simp only [hv, ↓reduceDIte]
            have hvw : v ≠ w := by
              have hb := (mem_vertsOf_iff _ v).mp hv
              intro h; rw [h] at hb; simp at hb
            rw [beq_eq_false_of_ne hvw, Bool.or_false]
            cases hvs : (v == x)
            · exact beq_eq_false_of_ne (fun h => by
                have hval := congrArg (fun j : Fin (vertsOf (fun z => z != w)).length =>
                  (vertsOf (fun z => z != w))[j.val]'j.isLt) h
                rw [getElem_findFin, getElem_findFin] at hval
                rw [hval, beq_self_eq_true] at hvs; cases hvs)
            · have heq : findFin (vertsOf (fun z => z != w)) v hv = s' :=
                getElem_inj_of_noDup (noDup_vertsOf _) (by rw [getElem_findFin, getElem_findFin, beq_iff_eq.mp hvs])
              rw [heq, beq_self_eq_true]
          · simp only [hv, ↓reduceDIte]
            have hvw : v = w := by
              apply Classical.byContradiction
              intro hne; exact hv (mem_vertsOf_ne hne)
            subst v
            have heqs : findFin (vertsOf (fun z => z != w)) x hx_mem = s' :=
              getElem_inj_of_noDup (noDup_vertsOf _) (by simp only [s', getElem_findFin])
            rw [heqs, beq_self_eq_true, beq_self_eq_true, Bool.or_true]
        have hpart := cut_partition_add G X (fun v => v == w)
        have hI : ∀ v : Fin n, setInter X (fun z => z == w) v = (v == w) := by
          intro v; unfold setInter; rw [hXeq v]; dsimp only; cases (v == x) <;> cases (v == w) <;> rfl
        have hD : ∀ v : Fin n, setDiff X (fun z => z == w) v = (v == x) := by
          intro v; unfold setDiff; rw [hXeq v]; dsimp only
          cases hvw : (v == w)
          · cases (v == x) <;> rfl
          · rw [beq_iff_eq.mp hvw, beq_eq_false_of_ne hxw.symm]; rfl
        rw [cutSize_congr G hI, cutSize_congr G hD, crossEdges_congr G hI hD] at hpart
        have hcross_eq : G.crossEdges (fun z => z == w) (fun z => z == x) = cutDeg G w := by
          unfold Multigraph.crossEdges cutDeg Multigraph.cutSize
          apply countP_congr
          intro e _
          rw [crosses_singleton_of_loopless (hloop e)]
          cases hinc : isIncident G w e
          · unfold Multigraph.crossesBetween
            unfold isIncident at hinc
            cases hu : (G.u e == w) <;> cases hv : (G.v e == w) <;> simp_all
          · have hl := hnb e hinc (hloop e)
            rw [crossesBetween_of_isLink hl, beq_self_eq_true, beq_self_eq_true]
            rfl
        rw [hcross_eq] at hpart
        change cutDeg G w + cutDeg G x = G.cutSize X + 2 * cutDeg G w at hpart
        have hXterm : IsTerminalCut S X := by
          have ⟨s1, s2, hne, hs1, hs2⟩ := (setCard_ge_two_iff S).mp (by omega)
          by_cases h1 : s1 = x
          · have h2s : s2 ≠ x := fun h => hne (h1.trans h.symm)
            have h2w : s2 ≠ w := fun h => by rw [h, hwS] at hs2; cases hs2
            exact ⟨⟨x, hs, by rw [hXeq x]; simp⟩,
                   ⟨s2, hs2, by rw [hXeq s2, beq_eq_false_of_ne h2s, beq_eq_false_of_ne h2w]; rfl⟩⟩
          · have h1w : s1 ≠ w := fun h => by rw [h, hwS] at hs1; cases hs1
            exact ⟨⟨x, hs, by rw [hXeq x]; simp⟩,
                   ⟨s1, hs1, by rw [hXeq s1, beq_eq_false_of_ne h1, beq_eq_false_of_ne h1w]; rfl⟩⟩
        have hXge : L ≤ G.cutSize X := h.conn X hXterm
        change G.cutSize X = L
        omega
      · rw [← hds]
        apply cutSize_congr
        intro v
        unfold extendInducedCut
        by_cases hv : v ∈ vertsOf (fun z => z != w)
        · simp only [hv, ↓reduceDIte]
          cases hvs : (v == s)
          · exact beq_eq_false_of_ne (fun h => by
              have hval := congrArg (fun j : Fin (vertsOf (fun z => z != w)).length =>
                (vertsOf (fun z => z != w))[j.val]'j.isLt) h
              rw [getElem_findFin, getElem_findFin] at hval
              rw [hval, beq_self_eq_true] at hvs; cases hvs)
          · have heq : findFin (vertsOf (fun z => z != w)) v hv = s' :=
              getElem_inj_of_noDup (noDup_vertsOf _) (by rw [getElem_findFin, getElem_findFin, beq_iff_eq.mp hvs])
            rw [heq, beq_self_eq_true]
        · simp only [hv, ↓reduceDIte]
          have hvw : v = w := by
            apply Classical.byContradiction
            intro hne; exact hv (mem_vertsOf_ne hne)
          subst v
          have hne_xs' : findFin (vertsOf (fun z => z != w)) x hx_mem ≠ s' := by
            intro heq
            have hval := congrArg (fun j : Fin (vertsOf (fun z => z != w)).length =>
              (vertsOf (fun z => z != w))[j.val]'j.isLt) heq
            rw [getElem_findFin, getElem_findFin] at hval
            exact hsx hval.symm
          rw [beq_eq_false_of_ne hne_xs', beq_eq_false_of_ne hsw.symm])
    hpack')

private theorem minCE_absurd_deleteVertAddEdge_bc {k L n m : Nat} {G : Multigraph n m}
    {S : Fin n → Bool} (hk : 2 ≤ k) (hL : 2 * k - 2 ≤ L) (h : IsMinCounterexampleBC k L G S)
    {w x y : Fin n} {e1 e2 : Fin m}
    (hwS : S w = false) (hxw : x ≠ w) (hyw : y ≠ w) (hxy : x ≠ y)
    (hne : e1 ≠ e2) (hl1 : G.isLink e1 w x) (hl2 : G.isLink e2 w y)
    (hnb : ∀ e : Fin m, isIncident G w e = true → G.isLoop e = false →
      G.isLink e w x ∨ e = e2)
    (hcutDeg_w : cutDeg G w = 2 ∨ (cutDeg G w = 3 ∧ 2 ≤ G.crossEdges (fun z => z == w) (fun z => z == x))) :
    False := by
  have hS3 := minCE_three_le_S_bc hk hL h
  have hloop := minCE_loopless_bc h
  have hconn' := deleteVertAddEdge_termEdgeConn G S L hwS hxw hyw hl2 hnb h.conn
  have ⟨hvlt, helt⟩ := deleteVertAddEdge_size_lt G w hne
    (isIncident_of_isLink_bc hl1) (isIncident_of_isLink_bc hl2)
  have hpack' := h.ihNM _ _ (deleteVertAddEdge G w x y hxw hyw) (deleteVertTerminals w S)
    (setCard_deleteVertTerminals_bc w S hwS) (by omega)
    (deleteVert_nonempty h.nonempty hwS) hconn'
  refine h.noPack (deleteVertAddEdge_tightPacking_lift G hxw hyw hxy hl1 hl2 S hwS ?_ hpack')
  intro s hs hds
  have hsw : s ≠ w := fun h => by rw [h, hwS] at hs; cases hs
  let s' := findFin (vertsOf (fun v => v != w)) s (mem_vertsOf_ne hsw)
  unfold cutDeg
  rw [deleteVertAddEdge_cutSize G hxw hyw hl2 hnb (fun v' => v' == s')]
  have hx_mem := mem_vertsOf_ne hxw
  by_cases hsx : s = x
  · subst s
    let X : Fin n → Bool := extendInducedCut (fun v => v != w) (fun v' => v' == s')
      ((findFin (vertsOf (fun v => v != w)) x hx_mem) == s')
    have hXeq : ∀ v : Fin n, X v = ((v == x) || (v == w)) := by
      intro v
      dsimp only [X]; unfold extendInducedCut
      by_cases hv : v ∈ vertsOf (fun z => z != w)
      · simp only [hv, ↓reduceDIte]
        have hvw : v ≠ w := by
          have hb := (mem_vertsOf_iff _ v).mp hv
          intro h; rw [h] at hb; simp at hb
        rw [beq_eq_false_of_ne hvw, Bool.or_false]
        cases hvs : (v == x)
        · exact beq_eq_false_of_ne (fun h => by
            have hval := congrArg (fun j : Fin (vertsOf (fun z => z != w)).length =>
              (vertsOf (fun z => z != w))[j.val]'j.isLt) h
            rw [getElem_findFin, getElem_findFin] at hval
            rw [hval, beq_self_eq_true] at hvs; cases hvs)
        · have heq : findFin (vertsOf (fun z => z != w)) v hv = s' :=
            getElem_inj_of_noDup (noDup_vertsOf _) (by rw [getElem_findFin, getElem_findFin, beq_iff_eq.mp hvs])
          rw [heq, beq_self_eq_true]
      · simp only [hv, ↓reduceDIte]
        have hvw : v = w := by
          apply Classical.byContradiction
          intro hne; exact hv (mem_vertsOf_ne hne)
        subst v
        have heqs : findFin (vertsOf (fun z => z != w)) x hx_mem = s' :=
          getElem_inj_of_noDup (noDup_vertsOf _) (by simp only [s', getElem_findFin])
        rw [heqs, beq_self_eq_true, beq_self_eq_true, Bool.or_true]
    have hpart := cut_partition_add G X (fun v => v == w)
    have hI : ∀ v : Fin n, setInter X (fun z => z == w) v = (v == w) := by
      intro v; unfold setInter; rw [hXeq v]; dsimp only; cases (v == x) <;> cases (v == w) <;> rfl
    have hD : ∀ v : Fin n, setDiff X (fun z => z == w) v = (v == x) := by
      intro v; unfold setDiff; rw [hXeq v]; dsimp only
      cases hvw : (v == w)
      · cases (v == x) <;> rfl
      · rw [beq_iff_eq.mp hvw, beq_eq_false_of_ne hxw.symm]; rfl
    rw [cutSize_congr G hI, cutSize_congr G hD, crossEdges_congr G hI hD] at hpart
    change cutDeg G w + cutDeg G x = G.cutSize X + 2 * G.crossEdges (fun z => z == w) (fun z => z == x) at hpart
    have hXterm : IsTerminalCut S X := by
      have ⟨s1, s2, hne', hs1, hs2⟩ := (setCard_ge_two_iff S).mp (by omega)
      by_cases h1 : s1 = x
      · have h2s : s2 ≠ x := fun h => hne' (h1.trans h.symm)
        have h2w : s2 ≠ w := fun h => by rw [h, hwS] at hs2; cases hs2
        exact ⟨⟨x, hs, by rw [hXeq x]; simp⟩,
               ⟨s2, hs2, by rw [hXeq s2, beq_eq_false_of_ne h2s, beq_eq_false_of_ne h2w]; rfl⟩⟩
      · have h1w : s1 ≠ w := fun h => by rw [h, hwS] at hs1; cases hs1
        exact ⟨⟨x, hs, by rw [hXeq x]; simp⟩,
               ⟨s1, hs1, by rw [hXeq s1, beq_eq_false_of_ne h1, beq_eq_false_of_ne h1w]; rfl⟩⟩
    have hXge : L ≤ G.cutSize X := h.conn X hXterm
    cases hcutDeg_w with
    | inl hd2 =>
      have hge1 : 1 ≤ G.crossEdges (fun z => z == w) (fun z => z == x) :=
        crossEdges_pos_of_isLink hl1 (beq_self_eq_true w) (beq_self_eq_true x)
      have hge_y : 1 ≤ G.crossEdges (fun z => z == w) (fun z => z == y) :=
        crossEdges_pos_of_isLink hl2 (beq_self_eq_true w) (beq_self_eq_true y)
      have hle_deg : G.crossEdges (fun z => z == w) (fun z => z == x) +
          G.crossEdges (fun z => z == w) (fun z => z == y) ≤ cutDeg G w := by
        unfold Multigraph.crossEdges cutDeg Multigraph.cutSize
        apply countP_add2_le
        intro e
        unfold Multigraph.crossesBetween Multigraph.crosses b2n
        dsimp only
        by_cases huw : G.u e = w
        · by_cases hvw : G.v e = w
          · exfalso
            have hl := hloop e
            unfold Multigraph.isLoop at hl
            rw [huw, hvw, beq_self_eq_true] at hl
            cases hl
          · have h1 : (G.u e == w) = true := beq_iff_eq.mpr huw
            have h2 : (G.v e == w) = false := beq_eq_false_of_ne hvw
            by_cases hvx : G.v e = x
            · have h3 : (G.v e == x) = true := beq_iff_eq.mpr hvx
              have h4 : (G.v e == y) = false := beq_eq_false_of_ne (hvx.symm ▸ hxy)
              simp [h1, h2, h3, h4]
            · have h3 : (G.v e == x) = false := beq_eq_false_of_ne hvx
              by_cases hvy : G.v e = y
              · have h4 : (G.v e == y) = true := beq_iff_eq.mpr hvy
                simp [h1, h2, h3, h4]
              · have h4 : (G.v e == y) = false := beq_eq_false_of_ne hvy
                simp [h1, h2, h3, h4]
        · have h1 : (G.u e == w) = false := beq_eq_false_of_ne huw
          by_cases hvw : G.v e = w
          · have h2 : (G.v e == w) = true := beq_iff_eq.mpr hvw
            by_cases hux : G.u e = x
            · have h3 : (G.u e == x) = true := beq_iff_eq.mpr hux
              have h4 : (G.u e == y) = false := beq_eq_false_of_ne (hux.symm ▸ hxy)
              simp [h1, h2, h3, h4]
            · have h3 : (G.u e == x) = false := beq_eq_false_of_ne hux
              by_cases huy : G.u e = y
              · have h4 : (G.u e == y) = true := beq_iff_eq.mpr huy
                simp [h1, h2, h3, h4]
              · have h4 : (G.u e == y) = false := beq_eq_false_of_ne huy
                simp [h1, h2, h3, h4]
          · have h2 : (G.v e == w) = false := beq_eq_false_of_ne hvw
            simp [h1, h2]
      change G.cutSize X = L
      omega
    | inr hd3 =>
      exfalso; omega
  · rw [← hds]
    apply cutSize_congr
    intro v
    unfold extendInducedCut
    by_cases hv : v ∈ vertsOf (fun z => z != w)
    · simp only [hv, ↓reduceDIte]
      cases hvs : (v == s)
      · exact beq_eq_false_of_ne (fun h => by
          have hval := congrArg (fun j : Fin (vertsOf (fun z => z != w)).length =>
            (vertsOf (fun z => z != w))[j.val]'j.isLt) h
          rw [getElem_findFin, getElem_findFin] at hval
          rw [hval, beq_self_eq_true] at hvs; cases hvs)
      · have heq : findFin (vertsOf (fun z => z != w)) v hv = s' :=
          getElem_inj_of_noDup (noDup_vertsOf _) (by rw [getElem_findFin, getElem_findFin, beq_iff_eq.mp hvs])
        rw [heq, beq_self_eq_true]
    · simp only [hv, ↓reduceDIte]
      have hvw : v = w := by
        apply Classical.byContradiction
        intro hne; exact hv (mem_vertsOf_ne hne)
      subst v
      have hne_xs' : findFin (vertsOf (fun z => z != w)) x hx_mem ≠ s' := by
        intro heq
        have hval := congrArg (fun j : Fin (vertsOf (fun z => z != w)).length =>
          (vertsOf (fun z => z != w))[j.val]'j.isLt) heq
        rw [getElem_findFin, getElem_findFin] at hval
        exact hsx hval.symm
      rw [beq_eq_false_of_ne hne_xs', beq_eq_false_of_ne hsw.symm]

private theorem minCE_deg3_bc {k L n m : Nat} {G : Multigraph n m} {S : Fin n → Bool}
    (hk : 3 ≤ k) (hL : 2 * k - 2 ≤ L) (h : IsMinCounterexampleBC k L G S)
    (w : Fin n) (hwS : S w = false) : cutDeg G w = 3 := by
  have hS3 := minCE_three_le_S_bc (by omega) hL h
  have hloop := minCE_loopless_bc h
  have hdeg_eq : cutDeg G w = incDeg G w := cutDeg_eq_incDeg_of_loopless hloop w
  have hlen : (incidentEdges G w).length = incDeg G w := incidentEdges_length G w
  by_cases h0 : cutDeg G w = 0
  · exfalso
    have ⟨s, hs⟩ := h.nonempty
    have hsw : s ≠ w := fun heq => by rw [heq, hwS] at hs; cases hs
    apply minCE_absurd_single_neighbor_bc (by omega) hL h hwS hsw
    intro e hinc _
    have hmem : e ∈ incidentEdges G w := (mem_incidentEdges_iff G w e).mpr hinc
    cases hlist : incidentEdges G w with
    | nil => rw [hlist] at hmem; cases hmem
    | cons _ _ => rw [hlist] at hlen; simp at hlen; omega
  · by_cases h1 : cutDeg G w = 1
    · exfalso
      cases hlist : incidentEdges G w with
      | nil => rw [hlist] at hlen; simp at hlen; omega
      | cons e1 tl =>
        cases tl with
        | cons _ _ => rw [hlist] at hlen; simp at hlen; omega
        | nil =>
          have hinc1 : isIncident G w e1 = true :=
            (mem_incidentEdges_iff G w e1).mp (by rw [hlist]; exact List.Mem.head _)
          let x := otherEndpoint G w e1
          have hl1 : G.isLink e1 w x := isLink_otherEndpoint hinc1
          have hxw : x ≠ w := otherEndpoint_ne_of_loopless (hloop e1) hinc1
          apply minCE_absurd_single_neighbor_bc (by omega) hL h hwS hxw
          intro e hinc _
          have hmem : e ∈ [e1] := hlist ▸ (mem_incidentEdges_iff G w e).mpr hinc
          cases hmem with
          | head => exact hl1
          | tail _ hm => cases hm
    · by_cases h2 : cutDeg G w = 2
      · exfalso
        cases hlist : incidentEdges G w with
        | nil => rw [hlist] at hlen; simp at hlen; omega
        | cons e1 tl =>
          cases tl with
          | nil => rw [hlist] at hlen; simp at hlen; omega
          | cons e2 tl2 =>
            cases tl2 with
            | cons _ _ => rw [hlist] at hlen; simp at hlen; omega
            | nil =>
              have hnd : NoDup [e1, e2] := hlist ▸ noDup_incidentEdges G w
              have hne : e1 ≠ e2 := by
                cases hnd with
                | cons hnot _ => exact fun heq => by subst heq; exact hnot (List.Mem.head _)
              have hinc1 : isIncident G w e1 = true :=
                (mem_incidentEdges_iff G w e1).mp (by rw [hlist]; exact List.Mem.head _)
              have hinc2 : isIncident G w e2 = true :=
                (mem_incidentEdges_iff G w e2).mp (by rw [hlist]; exact List.Mem.tail _ (List.Mem.head _))
              let x := otherEndpoint G w e1
              let y := otherEndpoint G w e2
              have hl1 : G.isLink e1 w x := isLink_otherEndpoint hinc1
              have hl2 : G.isLink e2 w y := isLink_otherEndpoint hinc2
              have hxw : x ≠ w := otherEndpoint_ne_of_loopless (hloop e1) hinc1
              have hyw : y ≠ w := otherEndpoint_ne_of_loopless (hloop e2) hinc2
              have hall : ∀ e : Fin m, isIncident G w e = true → e = e1 ∨ e = e2 := by
                intro e hinc
                have hmem : e ∈ [e1, e2] := hlist ▸ (mem_incidentEdges_iff G w e).mpr hinc
                cases hmem with
                | head => exact Or.inl rfl
                | tail _ hm =>
                  cases hm with
                  | head => exact Or.inr rfl
                  | tail _ hm2 => cases hm2
              by_cases hxy : x = y
              · apply minCE_absurd_single_neighbor_bc (by omega) hL h hwS hxw
                intro e hinc _
                cases hall e hinc with
                | inl he => rw [he]; exact hl1
                | inr he => rw [he, hxy]; exact hl2
              · apply minCE_absurd_deleteVertAddEdge_bc (by omega) hL h hwS hxw hyw hxy hne hl1 hl2
                  (fun e hinc _ => by
                    cases hall e hinc with
                    | inl he => rw [he]; exact Or.inl hl1
                    | inr he => exact Or.inr he)
                  (Or.inl h2)
      · by_cases h4 : 4 ≤ cutDeg G w
        · exfalso
          cases terminal_splitting_off_graphOps_allL G S L w (by omega) hloop hwS h.conn
              (minCE_edgeCritical_bc (by omega) hL h) h4 with
          | inl hsame =>
            have ⟨e1, e2, x, hne, hl1, hl2, hconn'⟩ := hsame
            have hlt := splitOffSame_edges_lt hne
            have hpack' := h.ihNM n (keptEdges e1 e2).length (splitOffSame G e1 e2) S
              rfl (by omega) h.nonempty hconn'
            refine h.noPack (tightPacking_lift_of_embedding (G' := splitOffSame G e1 e2) id
              (fun i => (keptEdges e1 e2)[i.val]'i.isLt)
              (fun _ _ heq => heq)
              (fun _ _ heq => getElem_inj_of_noDup (noDup_filter _ (noDup_finRange m)) heq)
              (fun _ => isLink_self G _)
              (fun s hs => ⟨s, rfl, hs⟩)
              (fun s hs hds => by
                refine ⟨s, rfl, hs, ?_⟩
                have hsw : (w == s) = false := beq_eq_false_of_ne (fun h => by rw [h, hs] at hwS; cases hwS)
                unfold cutDeg
                rw [splitOffSame_cutSize G hne hl1 hl2 (fun v => v == s) hsw]
                cases hxs : (x == s)
                · exact hds
                · exfalso
                  have hterm : IsTerminalCut S (fun v => v == s) := by
                    have ⟨s1, s2, hne', hs1, hs2⟩ := (setCard_ge_two_iff S).mp (by omega)
                    by_cases h1' : s1 = s
                    · exact ⟨⟨s, hs, beq_self_eq_true s⟩, ⟨s2, hs2, beq_eq_false_of_ne (fun h => hne' (h1'.trans h.symm))⟩⟩
                    · exact ⟨⟨s, hs, beq_self_eq_true s⟩, ⟨s1, hs1, beq_eq_false_of_ne h1'⟩⟩
                  have hge' := hconn' (fun v => v == s) hterm
                  rw [splitOffSame_cutSize G hne hl1 hl2 (fun v => v == s) hsw, hxs] at hge'
                  unfold cutDeg at hds; simp at hge'; omega)
              hpack')
          | inr hdiff =>
            have ⟨e1, e2, x, y, hne, hxy, hl1, hl2, hconn'⟩ := hdiff
            have hlt := splitOffDiff_edges_lt hne
            have hpack' := h.ihNM n ((keptEdges e1 e2).length + 1)
              (splitOffDiff G e1 e2 x y) S rfl (by omega) h.nonempty hconn'
            exact h.noPack (splitOffDiff_tightPacking_lift G hne hxy hl1 hl2 S hwS hpack')
        · omega

private theorem minCE_distNeighbors_bc {k L n m : Nat} {G : Multigraph n m} {S : Fin n → Bool}
    (hk : 3 ≤ k) (hL : 2 * k - 2 ≤ L) (h : IsMinCounterexampleBC k L G S)
    {w x y : Fin n} {e1 e2 : Fin m}
    (hwS : S w = false) (hne : e1 ≠ e2)
    (hl1 : G.isLink e1 w x) (hl2 : G.isLink e2 w y) : x ≠ y := by
  intro hxy
  subst y
  have hloop := minCE_loopless_bc h
  have hdeg3 := minCE_deg3_bc hk hL h w hwS
  have hdeg_eq := cutDeg_eq_incDeg_of_loopless hloop w
  have hlen : (incidentEdges G w).length = incDeg G w := incidentEdges_length G w
  cases hlist : incidentEdges G w with
  | nil => rw [hlist] at hlen; simp at hlen; omega
  | cons a tl1 =>
    cases tl1 with
    | nil => rw [hlist] at hlen; simp at hlen; omega
    | cons b tl2 =>
      cases tl2 with
      | nil => rw [hlist] at hlen; simp at hlen; omega
      | cons c tl3 =>
        cases tl3 with
        | cons _ _ => rw [hlist] at hlen; simp at hlen; omega
        | nil =>
          have hall3 : ∀ e : Fin m, isIncident G w e = true → e = a ∨ e = b ∨ e = c := by
            intro e hinc
            have hmem : e ∈ [a, b, c] := hlist ▸ (mem_incidentEdges_iff G w e).mpr hinc
            cases hmem with
            | head => exact Or.inl rfl
            | tail _ h1 =>
              cases h1 with
              | head => exact Or.inr (Or.inl rfl)
              | tail _ h2 =>
                cases h2 with
                | head => exact Or.inr (Or.inr rfl)
                | tail _ h3 => cases h3
          have hinc_a : isIncident G w a = true :=
            (mem_incidentEdges_iff G w a).mp (by rw [hlist]; exact List.Mem.head _)
          have hinc_b : isIncident G w b = true :=
            (mem_incidentEdges_iff G w b).mp (by rw [hlist]; exact List.Mem.tail _ (List.Mem.head _))
          have hinc_c : isIncident G w c = true :=
            (mem_incidentEdges_iff G w c).mp
              (by rw [hlist]; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
          have h1_in := hall3 e1 (isIncident_of_isLink_bc hl1)
          have h2_in := hall3 e2 (isIncident_of_isLink_bc hl2)
          have ⟨e3, hinc3, hall_e⟩ :
              ∃ e3 : Fin m, isIncident G w e3 = true ∧
                ∀ e : Fin m, isIncident G w e = true → e = e1 ∨ e = e2 ∨ e = e3 := by
            rcases h1_in with rfl | rfl | rfl <;> rcases h2_in with h2eq | h2eq | h2eq
            · exact absurd h2eq.symm hne
            · subst h2eq; exact ⟨c, hinc_c, fun e he => hall3 e he⟩
            · subst h2eq
              exact ⟨b, hinc_b, fun e he => by
                rcases hall3 e he with rfl | rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr (Or.inr rfl)
                · exact Or.inr (Or.inl rfl)⟩
            · subst h2eq
              exact ⟨c, hinc_c, fun e he => by
                rcases hall3 e he with rfl | rfl | rfl
                · exact Or.inr (Or.inl rfl)
                · exact Or.inl rfl
                · exact Or.inr (Or.inr rfl)⟩
            · exact absurd h2eq.symm hne
            · subst h2eq
              exact ⟨a, hinc_a, fun e he => by
                rcases hall3 e he with rfl | rfl | rfl
                · exact Or.inr (Or.inr rfl)
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)⟩
            · subst h2eq
              exact ⟨b, hinc_b, fun e he => by
                rcases hall3 e he with rfl | rfl | rfl
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr rfl)
                · exact Or.inl rfl⟩
            · subst h2eq
              exact ⟨a, hinc_a, fun e he => by
                rcases hall3 e he with rfl | rfl | rfl
                · exact Or.inr (Or.inr rfl)
                · exact Or.inr (Or.inl rfl)
                · exact Or.inl rfl⟩
            · exact absurd h2eq.symm hne
          let z := otherEndpoint G w e3
          have hl3 : G.isLink e3 w z := isLink_otherEndpoint hinc3
          have hzw : z ≠ w := otherEndpoint_ne_of_loopless (hloop e3) hinc3
          have hxw : x ≠ w := (ne_of_isLink_loopless_bc (hloop e1) hl1).symm
          by_cases hzx : z = x
          · apply minCE_absurd_single_neighbor_bc (by omega) hL h hwS hxw
            intro e hinc _
            rcases hall_e e hinc with rfl | rfl | rfl
            · exact hl1
            · exact hl2
            · exact hzx ▸ hl3
          · have hne13 : e1 ≠ e3 := by
              intro heq; subst heq
              cases isLink_eq_pairs hl1 hl3 with
              | inl heqs => exact hzx heqs.2.symm
              | inr heqs => exact hxw heqs.2
            have hcross2 : 2 ≤ G.crossEdges (fun v => v == w) (fun v => v == x) := by
              have hrem := countP_remove_two (G.crossesBetween (fun v => v == w) (fun v => v == x))
                (noDup_finRange m) (mem_finRange e1) (mem_finRange e2) hne
              rw [crossesBetween_of_isLink hl1, crossesBetween_of_isLink hl2,
                  beq_self_eq_true w, beq_self_eq_true x] at hrem
              change _ + 1 + 1 = G.crossEdges (fun v => v == w) (fun v => v == x) at hrem
              omega
            apply minCE_absurd_deleteVertAddEdge_bc (by omega) hL h hwS hxw hzw (fun h => hzx h.symm) hne13 hl1 hl3
              (fun e hinc _ => by
                rcases hall_e e hinc with rfl | rfl | rfl
                · exact Or.inl hl1
                · exact Or.inl hl2
                · exact Or.inr rfl)
              (Or.inr ⟨hdeg3, hcross2⟩)

/-! ### Singleton-Shore Contraction with `TightUnusedAt` (`firstEdge` Injection) -/

private def unprojOutsideBC {n : Nat} (A : Fin n → Bool) (fallback : Fin n)
    (x' : Fin ((outsideVerts A).length + 1)) : Fin n :=
  if hx : x'.val < (outsideVerts A).length then (outsideVerts A)[x'.val]'hx else fallback

private theorem unprojOutsideBC_val_lt {n : Nat} (A : Fin n → Bool)
    {x' : Fin ((outsideVerts A).length + 1)} (hne : x' ≠ contractVertex A) :
    x'.val < (outsideVerts A).length := by
  have hlt := x'.isLt
  by_cases h : x'.val < (outsideVerts A).length
  · exact h
  · exfalso; apply hne; apply Fin.ext; simp only [contractVertex]; omega

private theorem unprojOutsideBC_not_mem {n : Nat} (A : Fin n → Bool) (fallback : Fin n)
    {x' : Fin ((outsideVerts A).length + 1)} (hne : x' ≠ contractVertex A) :
    A (unprojOutsideBC A fallback x') = false := by
  have hlt := unprojOutsideBC_val_lt A hne
  simp only [unprojOutsideBC, hlt, ↓reduceDIte]
  exact (mem_outsideVerts_iff A _).mp (getElem_mem_list (outsideVerts A) x'.val hlt)

private theorem contractProj_unprojOutsideBC {n : Nat} (A : Fin n → Bool) (fallback : Fin n)
    {x' : Fin ((outsideVerts A).length + 1)} (hne : x' ≠ contractVertex A) :
    contractProj A (unprojOutsideBC A fallback x') = x' := by
  have hlt := unprojOutsideBC_val_lt A hne
  simp only [unprojOutsideBC, hlt, ↓reduceDIte]
  rw [contractProj_outside_getElem A ⟨x'.val, hlt⟩]

private theorem unprojOutsideBC_contractProj {n : Nat} (A : Fin n → Bool) (fallback : Fin n)
    {v : Fin n} (hv : A v = false) :
    unprojOutsideBC A fallback (contractProj A v) = v := by
  have hne := contractProj_ne_of_not_mem A hv
  exact contractProj_inj_outside A (unprojOutsideBC_not_mem A fallback hne) hv
    (contractProj_unprojOutsideBC A fallback hne)

private theorem isLink_unprojOutsideBC {n m : Nat} {G : Multigraph n m} (A : Fin n → Bool)
    (fallback : Fin n) {idx : Fin (contractEdges G A).length}
    {x' y' : Fin ((outsideVerts A).length + 1)}
    (hx' : x' ≠ contractVertex A) (hy' : y' ≠ contractVertex A)
    (hlink : (contractShore G A).isLink idx x' y') :
    G.isLink (contractEdgeMap G A idx)
      (unprojOutsideBC A fallback x') (unprojOutsideBC A fallback y') := by
  have hAx := unprojOutsideBC_not_mem A fallback hx'
  have hAy := unprojOutsideBC_not_mem A fallback hy'
  have hpx := contractProj_unprojOutsideBC A fallback hx'
  have hpy := contractProj_unprojOutsideBC A fallback hy'
  unfold Multigraph.isLink contractShore at hlink
  unfold contractEdgeMap
  cases hlink with
  | inl h =>
    have hu_f : A (G.u ((contractEdges G A)[idx.val]'idx.isLt)) = false := by
      cases hAu : A (G.u ((contractEdges G A)[idx.val]'idx.isLt))
      · rfl
      · exact absurd ((contractProj_of_mem A hAu).symm.trans h.1).symm hx'
    have hv_f : A (G.v ((contractEdges G A)[idx.val]'idx.isLt)) = false := by
      cases hAv : A (G.v ((contractEdges G A)[idx.val]'idx.isLt))
      · rfl
      · exact absurd ((contractProj_of_mem A hAv).symm.trans h.2).symm hy'
    exact Or.inl ⟨contractProj_inj_outside A hu_f hAx (h.1.trans hpx.symm),
                  contractProj_inj_outside A hv_f hAy (h.2.trans hpy.symm)⟩
  | inr h =>
    have hu_f : A (G.u ((contractEdges G A)[idx.val]'idx.isLt)) = false := by
      cases hAu : A (G.u ((contractEdges G A)[idx.val]'idx.isLt))
      · rfl
      · exact absurd ((contractProj_of_mem A hAu).symm.trans h.1).symm hy'
    have hv_f : A (G.v ((contractEdges G A)[idx.val]'idx.isLt)) = false := by
      cases hAv : A (G.v ((contractEdges G A)[idx.val]'idx.isLt))
      · rfl
      · exact absurd ((contractProj_of_mem A hAv).symm.trans h.2).symm hx'
    exact Or.inr ⟨contractProj_inj_outside A hu_f hAy (h.1.trans hpy.symm),
                  contractProj_inj_outside A hv_f hAx (h.2.trans hpx.symm)⟩

private def liftWalkOutsideBC {n m : Nat} {G : Multigraph n m} (A : Fin n → Bool)
    {T' : Subgraph (contractShore G A)} {H : Subgraph G} (fallback : Fin n) :
    ∀ {x' y' : Fin ((outsideVerts A).length + 1)} (w : Walk T' x' y'),
      (∀ idx, idx ∈ w.edgeList → H.edges (contractEdgeMap G A idx) = true) →
      (∀ z', z' ∈ w.vertList → z' ≠ contractVertex A) →
      H.verts (unprojOutsideBC A fallback x') = true →
      Walk H (unprojOutsideBC A fallback x') (unprojOutsideBC A fallback y')
  | _, _, .nil _, _, _, hx => .nil hx
  | _, _, @Walk.cons _ _ _ _ x' y' _ idx _ hlink rest, hE, hV, _ =>
    have hx' : x' ≠ contractVertex A := hV x' (List.Mem.head _)
    have hy' : y' ≠ contractVertex A := hV y' (List.Mem.tail _ rest.start_mem_vertList)
    have hle := isLink_unprojOutsideBC A fallback hx' hy' hlink
    have heH : H.edges (contractEdgeMap G A idx) = true := hE idx (List.Mem.head _)
    have hyH : H.verts (unprojOutsideBC A fallback y') = true := by
      cases hle with
      | inl h => exact h.2 ▸ H.v_mem _ heH
      | inr h => exact h.1 ▸ H.u_mem _ heH
    .cons (contractEdgeMap G A idx) heH hle
      (liftWalkOutsideBC A fallback rest
        (fun i hi => hE i (List.Mem.tail _ hi))
        (fun z hz => hV z (List.Mem.tail _ hz))
        hyH)

private theorem liftWalkOutsideBC_edgeList {n m : Nat} {G : Multigraph n m} (A : Fin n → Bool)
    {T' : Subgraph (contractShore G A)} {H : Subgraph G} (fallback : Fin n) :
    ∀ {x' y' : Fin ((outsideVerts A).length + 1)} (w : Walk T' x' y')
      (hE : ∀ idx, idx ∈ w.edgeList → H.edges (contractEdgeMap G A idx) = true)
      (hV : ∀ z', z' ∈ w.vertList → z' ≠ contractVertex A)
      (hx : H.verts (unprojOutsideBC A fallback x') = true),
      (liftWalkOutsideBC A fallback w hE hV hx).edgeList = w.edgeList.map (contractEdgeMap G A)
  | _, _, .nil _, _, _, _ => rfl
  | _, _, .cons _ _ _ rest, hE, hV, hx => by
    simp only [liftWalkOutsideBC, Walk.edgeList, List.map_cons]
    exact congrArg (_ :: ·) (liftWalkOutsideBC_edgeList A fallback rest _ _ _)

private theorem walk_verts_mem_of_mem_vertList_bc {n m : Nat} {G : Multigraph n m} {H : Subgraph G} :
    ∀ {x y : Fin n} (w : Walk H x y) (z : Fin n), z ∈ w.vertList → H.verts z = true
  | _, _, .nil hx, z, hz => by
    cases hz with
    | head => exact hx
    | tail _ h => cases h
  | _, _, .cons e he hlink rest, z, hz => by
    cases hz with
    | head => exact Walk.start_mem (.cons e he hlink rest)
    | tail _ hz' => exact walk_verts_mem_of_mem_vertList_bc rest z hz'

private theorem walk_vertList_reaches_start_bc {n m : Nat} {G : Multigraph n m} {H : Subgraph G} :
    ∀ {x y : Fin n} (w : Walk H x y) (z : Fin n), z ∈ w.vertList → Nonempty (Walk H z x)
  | x, _, .nil hx, z, hz => by
    cases hz with
    | head => exact ⟨.nil hx⟩
    | tail _ h => cases h
  | x, _, .cons e he hlink rest, z, hz => by
    cases hz with
    | head => exact ⟨.nil (Walk.start_mem (.cons e he hlink rest))⟩
    | tail _ hz' =>
      have ⟨wz⟩ := walk_vertList_reaches_start_bc rest z hz'
      exact ⟨wz.append (.cons e he (isLink_symm hlink)
        (.nil (Walk.start_mem (.cons e he hlink rest))))⟩

private def walkFirstEdgeOpt {n m : Nat} {G : Multigraph n m} {H : Subgraph G} :
    ∀ {x y : Fin n}, Walk H x y → Option (Fin m)
  | _, _, .nil _ => none
  | _, _, .cons e _ _ _ => some e

private theorem walkFirstEdgeOpt_spec {n m : Nat} {G : Multigraph n m} {H : Subgraph G} :
    ∀ {x y : Fin n} (w : Walk H x y),
      (walkFirstEdgeOpt w = none ∧ x = y) ∨
      (∃ e : Fin m, walkFirstEdgeOpt w = some e ∧ e ∈ w.edgeList ∧
        H.edges e = true ∧ ∃ z : Fin n, G.isLink e x z)
  | _, _, .nil _ => Or.inl ⟨rfl, rfl⟩
  | _, _, .cons e he hlink _ => Or.inr ⟨e, rfl, List.Mem.head _, he, _, hlink⟩

private theorem minCE_no_singleton_shore_bc {k L n m : Nat} {G : Multigraph n m} {S : Fin n → Bool}
    (hk : 2 ≤ k) (hL : 2 * k - 2 ≤ L) (h : IsMinCounterexampleBC k L G S) (A : Fin n → Bool)
    (h1 : setCard (setInter A S) = 1) (hA2 : 2 ≤ setCard A) (hcut : G.cutSize A = L) : False := by
  have hloop := minCE_loopless_bc h
  have hS3 := minCE_three_le_S_bc hk hL h
  have ⟨s, hs_iff⟩ := (setCard_eq_one_iff_bc (setInter A S)).mp h1
  have hs_both : setInter A S s = true := (hs_iff s).mpr rfl
  have ⟨hAs, hSs⟩ := Bool.and_eq_true_iff.mp hs_both
  let GA := contractShore G A
  let SA := contractTerminals A S
  let vA := contractVertex A
  have ⟨hvA_lt, heA_le⟩ := contractShore_size_lt G A hA2
  have hpackA : HasTightUnusedSteinerPacking GA SA k L :=
    h.ihNM _ _ GA SA
      (setCard_contractTerminals_of_singleton_bc A S h1)
      (by omega)
      (contractShore_nonempty A S h.nonempty)
      (contractShore_termEdgeConn G A S L h.conn)
  have ⟨T', hT'_trees, hT'_disj, hT'_unused⟩ := hpackA
  have hvA_SA : SA vA = true :=
    (contractTerminals_iff A S vA).mpr ⟨s, contractProj_of_mem A hAs, hSs⟩
  let B := setCompl A
  let GB := contractShore G B
  let vB := contractVertex B
  let sB := contractProj B s
  have hBs : B s = false := by simp [B, setCompl, hAs]
  have hsB_ne : sB ≠ vB := contractProj_ne_of_not_mem B hBs
  have hcutB_deg : GB.cutSize (fun x => x == vB) = L := by
    change cutDeg (contractShore G B) (contractVertex B) = L
    rw [contractShore_cutDeg_vertex G B, cutSize_compl G A, hcut]
  have ⟨t, hSt, hAt⟩ : ∃ t : Fin n, S t = true ∧ A t = false := by
    apply Classical.byContradiction
    intro hno
    have hle : setCard S ≤ setCard (setInter A S) := by
      apply setCard_le
      intro x hSx
      cases hAx : A x
      · exact absurd ⟨x, hSx, hAx⟩ hno
      · simp [setInter, hAx, hSx]
    omega
  have hcutB : ∀ Y : Fin ((outsideVerts B).length + 1) → Bool,
      Y sB = true → Y vB = false → L ≤ GB.cutSize Y := by
    intro Y hYs hYv
    rw [contractShore_cutSize G B Y]
    apply h.conn
    refine ⟨⟨s, hSs, hYs⟩, ⟨t, hSt, ?_⟩⟩
    have hBt : B t = true := by simp [B, setCompl, hAt]
    dsimp only; rw [contractProj_of_mem B hBt]; exact hYv
  have ⟨Q, hQ_disj⟩ := menger_boundary_paths GB sB vB hsB_ne L hcutB hcutB_deg
  let qEdges : Fin (contractEdges G B).length → List (Fin m) := fun j =>
    if hj : GB.crosses (fun x => x == vB) j = true then
      (Q j hj).edgeList.map (contractEdgeMap G B)
    else []
  have hqEdges_in_A : ∀ (j : Fin (contractEdges G B).length) (e : Fin m),
      e ∈ qEdges j → A (G.u e) = true ∧ A (G.v e) = true := by
    intro j e he
    dsimp only [qEdges] at he
    split at he
    · next hj =>
      have ⟨k', hk_mem, hk_eq⟩ := List.mem_map.mp he
      subst hk_eq
      have hk_av : (avoidVertSubgraph GB vB).edges k' = true := by
        suffices ∀ {x y : Fin ((outsideVerts B).length + 1)}
            (w : Walk (avoidVertSubgraph GB vB) x y) (k'' : Fin (contractEdges G B).length),
            k'' ∈ w.edgeList → (avoidVertSubgraph GB vB).edges k'' = true by
          exact this (Q j hj) k' hk_mem
        intro x y w
        induction w with
        | nil _ => intro _ hm; cases hm
        | cons e' he' _ _ ih =>
          intro k'' hm
          cases hm with
          | head => exact he'
          | tail _ hm' => exact ih k'' hm'
      have ⟨hu_ne, hv_ne⟩ := Bool.and_eq_true_iff.mp hk_av
      have hu_neq : GB.u k' ≠ vB := fun heq => by simp [heq] at hu_ne
      have hv_neq : GB.v k' ≠ vB := fun heq => by simp [heq] at hv_ne
      have hBu : B (G.u (contractEdgeMap G B k')) = false := by
        cases hB : B (G.u (contractEdgeMap G B k'))
        · rfl
        · exact absurd (contractProj_of_mem B hB) hu_neq
      have hBv : B (G.v (contractEdgeMap G B k')) = false := by
        cases hB : B (G.v (contractEdgeMap G B k'))
        · rfl
        · exact absurd (contractProj_of_mem B hB) hv_neq
      change (!A (G.u (contractEdgeMap G B k'))) = false at hBu
      change (!A (G.v (contractEdgeMap G B k'))) = false at hBv
      constructor
      · cases hAu : A (G.u (contractEdgeMap G B k')) <;> simp_all
      · cases hAv : A (G.v (contractEdgeMap G B k')) <;> simp_all
    · cases he
  have hqEdges_disj : ∀ (j1 j2 : Fin (contractEdges G B).length),
      j1 ≠ j2 → ∀ e : Fin m, e ∈ qEdges j1 → e ∉ qEdges j2 := by
    intro j1 j2 hne e he1 he2
    dsimp only [qEdges] at he1 he2
    split at he1
    · next hj1 =>
      split at he2
      · next hj2 =>
        have ⟨k1, hk1, heq1⟩ := List.mem_map.mp he1
        have ⟨k2, hk2, heq2⟩ := List.mem_map.mp he2
        have hkeq : k1 = k2 := contractEdgeMap_inj G B (heq1.trans heq2.symm)
        subst hkeq
        exact hQ_disj j1 hj1 j2 hj2 hne k1 hk1 hk2
      · cases he2
    · cases he1
  let inTiEdge : Fin k → Fin m → Bool := fun i e =>
    (List.finRange (contractEdges G A).length).any
      (fun idx => (contractEdgeMap G A idx == e) && (T' i).edges idx)
  have hinTiEdge_iff : ∀ (i : Fin k) (e : Fin m),
      inTiEdge i e = true ↔
        ∃ idx : Fin (contractEdges G A).length,
          contractEdgeMap G A idx = e ∧ (T' i).edges idx = true := by
    intro i e
    dsimp only [inTiEdge]
    simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
    constructor
    · intro ⟨idx, _, h1, h2⟩; exact ⟨idx, h1, h2⟩
    · intro ⟨idx, h1, h2⟩; exact ⟨idx, mem_finRange idx, h1, h2⟩
  let hEdges : Fin k → Fin m → Bool := fun i e =>
    inTiEdge i e ||
    (List.finRange (contractEdges G B).length).any
      (fun j => inTiEdge i (contractEdgeMap G B j) && (qEdges j).any (fun e' => e' == e))
  let hVerts : Fin k → Fin n → Bool := fun i v =>
    (v == s) ||
    (!A v && (T' i).verts (contractProj A v)) ||
    (List.finRange m).any (fun e => hEdges i e && isIncident G v e)
  let H : Fin k → Subgraph G := fun i =>
    { verts := hVerts i
      edges := hEdges i
      u_mem := fun e he => by
        dsimp only [hVerts]
        apply Bool.or_eq_true_iff.mpr; right
        exact List.any_eq_true.mpr ⟨e, mem_finRange e, by
          simp [he, isIncident_of_isLink_bc (isLink_self G e)]⟩
      v_mem := fun e he => by
        dsimp only [hVerts]
        apply Bool.or_eq_true_iff.mpr; right
        exact List.any_eq_true.mpr ⟨e, mem_finRange e, by
          simp [he, isIncident_of_isLink_bc (isLink_symm (isLink_self G e))]⟩ }
  have hs_in_H : ∀ i : Fin k, (H i).verts s = true := fun i => by
    change hVerts i s = true; simp [hVerts]
  have hreach_outside : ∀ (i : Fin k) (v : Fin n),
      A v = false → (T' i).verts (contractProj A v) = true → Nonempty (Walk (H i) v s) := by
    intro i v hAv hTv
    have ⟨w'⟩ := (hT'_trees i).1.2 (contractProj A v) vA hTv ((hT'_trees i).2.2 vA hvA_SA)
    have hnotvA : (contractProj A v == vA) = false := by
      cases hb : (contractProj A v == vA)
      · rfl
      · exact absurd (beq_iff_eq.mp hb) (contractProj_ne_of_not_mem A hAv)
    have ⟨u', v', idx0, hidx0, hlink0, pref, hu'f, hv't, _, hpref, _, _⟩ :=
      w'.firstHit (fun x => x == vA) hnotvA (beq_self_eq_true vA)
    have hv'_eq : v' = vA := beq_iff_eq.mp hv't
    subst v'
    have hu'_ne : u' ≠ vA := fun heq => by simp [heq] at hu'f
    let e0 := contractEdgeMap G A idx0
    have he0_inTi : inTiEdge i e0 = true := (hinTiEdge_iff i e0).mpr ⟨idx0, rfl, hidx0⟩
    have he0_H : (H i).edges e0 = true := by change hEdges i e0 = true; simp [hEdges, he0_inTi]
    have hpref_E : ∀ idx, idx ∈ pref.edgeList → (H i).edges (contractEdgeMap G A idx) = true := by
      intro idx hidx_mem
      have hidx_T : (T' i).edges idx = true := by
        suffices ∀ {a b : Fin ((outsideVerts A).length + 1)} (r : Walk (T' i) a b)
            (k' : Fin (contractEdges G A).length), k' ∈ r.edgeList → (T' i).edges k' = true by
          exact this pref idx hidx_mem
        intro a b r
        induction r with
        | nil _ => intro _ hm; cases hm
        | cons e' he' _ _ ih =>
          intro k' hm
          cases hm with
          | head => exact he'
          | tail _ hm' => exact ih k' hm'
      change hEdges i (contractEdgeMap G A idx) = true
      have hin : inTiEdge i (contractEdgeMap G A idx) = true :=
        (hinTiEdge_iff i _).mpr ⟨idx, rfl, hidx_T⟩
      simp [hEdges, hin]
    have hpref_V : ∀ z', z' ∈ pref.vertList → z' ≠ vA := fun z' hz' heq => by
      have hfz := hpref z' hz'; simp [heq] at hfz
    have hv_H : (H i).verts (unprojOutsideBC A v (contractProj A v)) = true := by
      rw [unprojOutsideBC_contractProj A v hAv]
      change hVerts i v = true; simp [hVerts, hAv, hTv]
    let wPref_raw := liftWalkOutsideBC A v pref hpref_E hpref_V hv_H
    let u := unprojOutsideBC A v u'
    let wPref : Walk (H i) v u := unprojOutsideBC_contractProj A v hAv ▸ wPref_raw
    have hAu : A u = false := unprojOutsideBC_not_mem A v hu'_ne
    have hpu : contractProj A u = u' := contractProj_unprojOutsideBC A v hu'_ne
    have hcross_e0 : G.crosses A e0 = true := by
      have hinc_vA : isIncident (contractShore G A) vA idx0 = true :=
        isIncident_of_isLink_bc (isLink_symm hlink0)
      exact (contractShore_incident_vertex_iff G A idx0).mp hinc_vA
    have hnotbothB : !(B (G.u e0) && B (G.v e0)) = true := by
      unfold Multigraph.crosses at hcross_e0
      change !((!A (G.u e0)) && (!A (G.v e0))) = true
      cases hu0 : A (G.u e0) <;> cases hv0 : A (G.v e0) <;> simp_all
    have ⟨j0, hj0_eq⟩ := contractEdgeMap_surj G B hnotbothB
    have hj0_cross : GB.crosses (fun x => x == vB) j0 = true := by
      have hGB_loop : GB.isLoop j0 = false := contractShore_loopless B hloop j0
      rw [crosses_singleton_of_loopless hGB_loop]
      apply (contractShore_incident_vertex_iff G B j0).mpr
      rw [hj0_eq, crosses_compl G A e0]
      exact hcross_e0
    have hQ_E : ∀ k', k' ∈ (Q j0 hj0_cross).edgeList → (H i).edges (contractEdgeMap G B k') = true := by
      intro k' hk'
      change hEdges i (contractEdgeMap G B k') = true
      apply Bool.or_eq_true_iff.mpr; right
      refine List.any_eq_true.mpr ⟨j0, mem_finRange j0, ?_⟩
      apply Bool.and_eq_true_iff.mpr
      refine ⟨hj0_eq.symm ▸ he0_inTi, ?_⟩
      apply List.any_eq_true.mpr
      refine ⟨contractEdgeMap G B k', ?_, beq_self_eq_true _⟩
      dsimp only [qEdges]
      simp only [hj0_cross, ↓reduceDIte]
      exact List.mem_map.mpr ⟨k', hk', rfl⟩
    have hQ_V : ∀ z', z' ∈ (Q j0 hj0_cross).vertList → z' ≠ vB := fun z' hz' heq => by
      have hm := walk_verts_mem_of_mem_vertList_bc (Q j0 hj0_cross) z' hz'
      unfold avoidVertSubgraph at hm; simp [heq] at hm
    have hs_H' : (H i).verts (unprojOutsideBC B s sB) = true := by
      rw [unprojOutsideBC_contractProj B s hBs]; exact hs_in_H i
    let wQ_raw := liftWalkOutsideBC B s (Q j0 hj0_cross) hQ_E hQ_V hs_H'
    let a0 := unprojOutsideBC B s (nonTargetEndpoint GB vB j0)
    let wQ : Walk (H i) s a0 := unprojOutsideBC_contractProj B s hBs ▸ wQ_raw
    have hl_e0 : G.isLink e0 u a0 := by
      dsimp only [GA] at hlink0
      unfold Multigraph.isLink contractShore at hlink0
      cases hlink0 with
      | inl h0 =>
        have hAu0 : A (G.u e0) = false := by
          cases h1' : A (G.u e0)
          · rfl
          · exact absurd ((contractProj_of_mem A h1').symm.trans h0.1).symm hu'_ne
        have hAv0 : A (G.v e0) = true := (contractProj_eq_vertex_iff A (G.v e0)).mp h0.2
        have hu_eq : G.u e0 = u := contractProj_inj_outside A hAu0 hAu (h0.1.trans hpu.symm)
        have hBu0 : B (G.u e0) = true := by simp [B, setCompl, hAu0]
        have hBv0 : B (G.v e0) = false := by simp [B, setCompl, hAv0]
        have hGB_u : GB.u j0 = vB := by
          change contractProj B (G.u (contractEdgeMap G B j0)) = vB
          rw [hj0_eq]; exact contractProj_of_mem B hBu0
        have hGB_v : GB.v j0 = contractProj B (G.v e0) := by
          change contractProj B (G.v (contractEdgeMap G B j0)) = contractProj B (G.v e0)
          rw [hj0_eq]
        have ha0_eq : a0 = G.v e0 := by
          dsimp only [a0, nonTargetEndpoint]
          simp only [hGB_u, beq_self_eq_true, ↓reduceIte, hGB_v]
          exact unprojOutsideBC_contractProj B s hBv0
        exact Or.inl ⟨hu_eq, ha0_eq.symm⟩
      | inr h0 =>
        have hAu0 : A (G.u e0) = true := (contractProj_eq_vertex_iff A (G.u e0)).mp h0.1
        have hAv0 : A (G.v e0) = false := by
          cases h1' : A (G.v e0)
          · rfl
          · exact absurd ((contractProj_of_mem A h1').symm.trans h0.2).symm hu'_ne
        have hv_eq : G.v e0 = u := contractProj_inj_outside A hAv0 hAu (h0.2.trans hpu.symm)
        have hBu0 : B (G.u e0) = false := by simp [B, setCompl, hAu0]
        have hGB_u_ne : GB.u j0 ≠ vB := by
          change contractProj B (G.u (contractEdgeMap G B j0)) ≠ vB
          rw [hj0_eq]; exact contractProj_ne_of_not_mem B hBu0
        have hGB_u : GB.u j0 = contractProj B (G.u e0) := by
          change contractProj B (G.u (contractEdgeMap G B j0)) = contractProj B (G.u e0)
          rw [hj0_eq]
        have hbeq_f : (GB.u j0 == vB) = false := beq_eq_false_of_ne hGB_u_ne
        have ha0_eq : a0 = G.u e0 := by
          dsimp only [a0, nonTargetEndpoint]
          rw [hbeq_f]
          simp only [Bool.false_eq_true, ↓reduceIte, hGB_u]
          exact unprojOutsideBC_contractProj B s hBu0
        exact Or.inr ⟨ha0_eq.symm, hv_eq⟩
    exact ⟨wPref.append (.cons e0 he0_H hl_e0 wQ.reverse)⟩
  have hreach_all : ∀ (i : Fin k) (v : Fin n),
      (H i).verts v = true → Nonempty (Walk (H i) v s) := by
    intro i v hv
    change hVerts i v = true at hv
    dsimp only [hVerts] at hv
    cases Bool.or_eq_true_iff.mp hv with
    | inl h12 =>
      cases Bool.or_eq_true_iff.mp h12 with
      | inl hvs =>
        have heq : v = s := beq_iff_eq.mp hvs
        subst heq; exact ⟨.nil (hs_in_H i)⟩
      | inr hout =>
        have ⟨hnotA, hTv⟩ := Bool.and_eq_true_iff.mp hout
        have hAv : A v = false := by cases h1' : A v <;> simp_all
        exact hreach_outside i v hAv hTv
    | inr hinc_any =>
      have ⟨e, _, he_and⟩ := List.any_eq_true.mp hinc_any
      have ⟨heH, hinc⟩ := Bool.and_eq_true_iff.mp he_and
      have heH_orig := heH
      dsimp only [hEdges] at heH
      cases Bool.or_eq_true_iff.mp heH with
      | inl hTi =>
        have ⟨idx, hidx_eq, hidx_T⟩ := (hinTiEdge_iff i e).mp hTi
        let u := otherEndpoint G v e
        have hlink_vu : G.isLink e v u := isLink_otherEndpoint hinc
        cases hAv : A v
        · have hTv : (T' i).verts (contractProj A v) = true := by
            cases hlink_vu with
            | inl hl =>
              have hu := (T' i).u_mem idx hidx_T
              change (T' i).verts (contractProj A (G.u (contractEdgeMap G A idx))) = true at hu
              rw [hidx_eq, hl.1] at hu; exact hu
            | inr hl =>
              have hv' := (T' i).v_mem idx hidx_T
              change (T' i).verts (contractProj A (G.v (contractEdgeMap G A idx))) = true at hv'
              rw [hidx_eq, hl.2] at hv'; exact hv'
          exact hreach_outside i v hAv hTv
        · have hnotboth := contractEdgeMap_mem G A idx
          rw [hidx_eq] at hnotboth
          have hAu : A u = false := by
            cases hlink_vu with
            | inl hl => rw [hl.1, hl.2, hAv] at hnotboth; cases h1' : A u <;> simp_all
            | inr hl => rw [hl.1, hl.2, hAv] at hnotboth; cases h1' : A u <;> simp_all
          have hTu : (T' i).verts (contractProj A u) = true := by
            cases hlink_vu with
            | inl hl =>
              have hv' := (T' i).v_mem idx hidx_T
              change (T' i).verts (contractProj A (G.v (contractEdgeMap G A idx))) = true at hv'
              rw [hidx_eq, hl.2] at hv'; exact hv'
            | inr hl =>
              have hu := (T' i).u_mem idx hidx_T
              change (T' i).verts (contractProj A (G.u (contractEdgeMap G A idx))) = true at hu
              rw [hidx_eq, hl.1] at hu; exact hu
          have ⟨wu⟩ := hreach_outside i u hAu hTu
          exact ⟨.cons e heH_orig hlink_vu wu⟩
      | inr hQ_any =>
        have ⟨j, _, hj_and⟩ := List.any_eq_true.mp hQ_any
        have ⟨hj_inTi, he_inQ⟩ := Bool.and_eq_true_iff.mp hj_and
        have ⟨e', he'_mem, he'_eq⟩ := List.any_eq_true.mp he_inQ
        have he_q : e ∈ qEdges j := beq_iff_eq.mp he'_eq ▸ he'_mem
        have hj_cross : GB.crosses (fun x => x == vB) j = true := by
          dsimp only [qEdges] at he_q
          split at he_q
          · assumption
          · cases he_q
        have hQ_E : ∀ k', k' ∈ (Q j hj_cross).edgeList → (H i).edges (contractEdgeMap G B k') = true := by
          intro k' hk'
          change hEdges i (contractEdgeMap G B k') = true
          apply Bool.or_eq_true_iff.mpr; right
          refine List.any_eq_true.mpr ⟨j, mem_finRange j, ?_⟩
          apply Bool.and_eq_true_iff.mpr
          refine ⟨hj_inTi, ?_⟩
          apply List.any_eq_true.mpr
          refine ⟨contractEdgeMap G B k', ?_, beq_self_eq_true _⟩
          dsimp only [qEdges]
          simp only [hj_cross, ↓reduceDIte]
          exact List.mem_map.mpr ⟨k', hk', rfl⟩
        have hQ_V : ∀ z', z' ∈ (Q j hj_cross).vertList → z' ≠ vB := fun z' hz' heq => by
          have hm := walk_verts_mem_of_mem_vertList_bc (Q j hj_cross) z' hz'
          unfold avoidVertSubgraph at hm; simp [heq] at hm
        have hs_H' : (H i).verts (unprojOutsideBC B s sB) = true := by
          rw [unprojOutsideBC_contractProj B s hBs]; exact hs_in_H i
        let wQ := liftWalkOutsideBC B s (Q j hj_cross) hQ_E hQ_V hs_H'
        have he_wQ : e ∈ wQ.edgeList := by
          rw [liftWalkOutsideBC_edgeList]
          dsimp only [qEdges] at he_q
          simp only [hj_cross, ↓reduceDIte] at he_q
          exact he_q
        have hv_wQ : v ∈ wQ.vertList :=
          (wQ.endpoints_mem_vertList he_wQ (isLink_otherEndpoint hinc)).1
        have ⟨wv⟩ := walk_vertList_reaches_start_bc wQ v hv_wQ
        exact ⟨unprojOutsideBC_contractProj B s hBs ▸ wv⟩
  have hH_conn : ∀ i : Fin k, (H i).IsConnected := by
    intro i
    refine ⟨⟨s, hs_in_H i⟩, fun x y hx hy => ?_⟩
    have ⟨wx⟩ := hreach_all i x hx
    have ⟨wy⟩ := hreach_all i y hy
    exact ⟨wx.append wy.reverse⟩
  have hH_S : ∀ (i : Fin k) (x : Fin n), S x = true → (H i).verts x = true := by
    intro i x hSx
    change hVerts i x = true
    cases hAx : A x
    · apply Bool.or_eq_true_iff.mpr; left
      apply Bool.or_eq_true_iff.mpr; right
      have hSx' : SA (contractProj A x) = true :=
        (contractTerminals_iff A S _).mpr ⟨x, rfl, hSx⟩
      simp [hAx, (hT'_trees i).2.2 (contractProj A x) hSx']
    · have hxs : x = s := (hs_iff x).mp (by simp [setInter, hAx, hSx])
      subst hxs; exact hs_in_H i
  have hTi_not_A : ∀ (r : Fin k) (e' : Fin m), inTiEdge r e' = true →
      ¬ (A (G.u e') = true ∧ A (G.v e') = true) := by
    intro r e' hTi ⟨hAu', hAv'⟩
    have ⟨idx, heq, _⟩ := (hinTiEdge_iff r e').mp hTi
    have hm := contractEdgeMap_mem G A idx
    rw [heq, hAu', hAv'] at hm
    cases hm
  have hH_disj : ∀ (i j : Fin k), i ≠ j → ∀ e : Fin m,
      (H i).edges e = true → (H j).edges e = false := by
    intro i j hij e hei
    cases hej : (H j).edges e
    · rfl
    · exfalso
      have hTi_disj : ∀ e', inTiEdge i e' = true → inTiEdge j e' = true → False := by
        intro e' hi' hj'
        have ⟨idx0, heq0, hT0⟩ := (hinTiEdge_iff i e').mp hi'
        have ⟨idx1, heq1, hT1⟩ := (hinTiEdge_iff j e').mp hj'
        have hidx : idx0 = idx1 := contractEdgeMap_inj G A (heq0.trans heq1.symm)
        subst hidx
        have hfalse := hT'_disj i j hij idx0 hT0
        rw [hfalse] at hT1; cases hT1
      change hEdges i e = true at hei
      change hEdges j e = true at hej
      dsimp only [hEdges] at hei hej
      cases Bool.or_eq_true_iff.mp hei with
      | inl hi_Ti =>
        cases Bool.or_eq_true_iff.mp hej with
        | inl hj_Ti => exact hTi_disj e hi_Ti hj_Ti
        | inr hj_Q =>
          have ⟨j1, _, hj1⟩ := List.any_eq_true.mp hj_Q
          have ⟨_, he1_q⟩ := Bool.and_eq_true_iff.mp hj1
          have ⟨e', he'_m, he'_eq⟩ := List.any_eq_true.mp he1_q
          exact hTi_not_A i e hi_Ti (hqEdges_in_A j1 e (beq_iff_eq.mp he'_eq ▸ he'_m))
      | inr hi_Q =>
        have ⟨j0, _, hj0⟩ := List.any_eq_true.mp hi_Q
        have ⟨hj0_Ti, he0_q⟩ := Bool.and_eq_true_iff.mp hj0
        have ⟨e0', he0'_m, he0'_eq⟩ := List.any_eq_true.mp he0_q
        have he_q0 : e ∈ qEdges j0 := beq_iff_eq.mp he0'_eq ▸ he0'_m
        cases Bool.or_eq_true_iff.mp hej with
        | inl hj_Ti => exact hTi_not_A j e hj_Ti (hqEdges_in_A j0 e he_q0)
        | inr hj_Q =>
          have ⟨j1, _, hj1⟩ := List.any_eq_true.mp hj_Q
          have ⟨hj1_Ti, he1_q⟩ := Bool.and_eq_true_iff.mp hj1
          have ⟨e1', he1'_m, he1'_eq⟩ := List.any_eq_true.mp he1_q
          have he_q1 : e ∈ qEdges j1 := beq_iff_eq.mp he1'_eq ▸ he1'_m
          by_cases hjeq : j0 = j1
          · subst hjeq
            exact hTi_disj (contractEdgeMap G B j0) hj0_Ti hj1_Ti
          · exact hqEdges_disj j0 j1 hjeq e he_q0 he_q1
  -- Step 4: Transfer `TightUnusedAt` to `H` (both `r ∉ A` and `r = s` via injective `firstEdge`).
  have hH_unused : TightUnusedAt G S L H := by
    intro r hrS hrDeg
    cases hAr : A r
    · -- Case 1: `r ∉ A`, so `contractProj A r` preserves degree and `contractEdgeMap G A` injects unused edges.
      let rA := contractProj A r
      have hrA_SA : SA rA = true := (contractTerminals_iff A S rA).mpr ⟨r, rfl, hrS⟩
      have hproj_beq : ∀ v : Fin n, (contractProj A v == rA) = (v == r) := by
        intro v
        cases hvr : (v == r)
        · exact beq_eq_false_of_ne (fun heq => by
            cases hAv : A v
            · have hv_eq : v = r := contractProj_inj_outside A hAv hAr heq
              rw [hv_eq, beq_self_eq_true] at hvr; cases hvr
            · rw [contractProj_of_mem A hAv] at heq
              exact contractProj_ne_of_not_mem A hAr heq.symm)
        · rw [beq_iff_eq.mp hvr, beq_self_eq_true]
      have hrA_deg : cutDeg GA rA = L := by
        unfold cutDeg
        rw [contractShore_cutSize G A (fun x' => x' == rA)]
        rw [cutSize_congr G hproj_beq]
        exact hrDeg
      have hbase := hT'_unused rA hrA_SA hrA_deg
      refine Nat.le_trans hbase ?_
      apply countP_le_of_inj_map (List.finRange _) (List.finRange m) _ _
        (contractEdgeMap G A) (noDup_finRange _)
      · intro idx _ _; exact mem_finRange (contractEdgeMap G A idx)
      · intro idx _ hidx
        have ⟨hcr, hnu⟩ := Bool.and_eq_true_iff.mp hidx
        have hcrG : G.crosses (fun x => x == r) (contractEdgeMap G A idx) = true := by
          dsimp only [GA] at hcr
          unfold Multigraph.crosses contractShore at hcr
          dsimp only at hcr
          unfold Multigraph.crosses contractEdgeMap
          rw [hproj_beq, hproj_beq] at hcr
          exact hcr
        refine Bool.and_eq_true_iff.mpr ⟨hcrG, ?_⟩
        cases ha : (List.finRange k).any (fun i => (H i).edges (contractEdgeMap G A idx))
        · rfl
        · exfalso
          have ⟨i, _, hi⟩ := List.any_eq_true.mp ha
          change hEdges i (contractEdgeMap G A idx) = true at hi
          dsimp only [hEdges] at hi
          cases Bool.or_eq_true_iff.mp hi with
          | inl hTi =>
            have ⟨idx', heq', hT'⟩ := (hinTiEdge_iff i _).mp hTi
            have hieq : idx' = idx := contractEdgeMap_inj G A heq'
            subst idx'
            have hany : (List.finRange k).any (fun c => (T' c).edges idx) = true :=
              List.any_eq_true.mpr ⟨i, mem_finRange i, hT'⟩
            rw [hany] at hnu; cases hnu
          | inr hQ_any =>
            have ⟨j, _, hj⟩ := List.any_eq_true.mp hQ_any
            have ⟨_, heq_j⟩ := Bool.and_eq_true_iff.mp hj
            have ⟨e', hm', heq'⟩ := List.any_eq_true.mp heq_j
            have ⟨hAu, hAv⟩ := hqEdges_in_A j (contractEdgeMap G A idx) (beq_iff_eq.mp heq' ▸ hm')
            unfold Multigraph.crosses at hcrG
            cases hu : (G.u (contractEdgeMap G A idx) == r) <;> cases hv : (G.v (contractEdgeMap G A idx) == r)
            · simp [hu, hv] at hcrG
            · rw [beq_iff_eq.mp hv, hAr] at hAv; cases hAv
            · rw [beq_iff_eq.mp hu, hAr] at hAu; cases hAu
            · simp [hu, hv] at hcrG
      · intro i1 _ i2 _ _ _ heq; exact contractEdgeMap_inj G A heq
    · -- Case 2: `r ∈ A`, so `r = s`! Use injective `firstEdge` on `Q` walks of unused `δ_G(A)` edges.
      have hrs : r = s := (hs_iff r).mp (by simp [setInter, hAr, hrS])
      subst r
      have hvA_deg : cutDeg GA vA = L := by
        change cutDeg (contractShore G A) (contractVertex A) = L
        rw [contractShore_cutDeg_vertex G A, hcut]
      have hbase := hT'_unused vA hvA_SA hvA_deg
      -- Construct `firstEdge` mapping each `idx` crossing `vA` in `GA` to its unique first edge at `s`.
      let firstEdge : Fin (contractEdges G A).length → Fin m := fun idx =>
        let e := contractEdgeMap G A idx
        if he : e ∈ contractEdges G B then
          let j := findFin (contractEdges G B) e he
          if hj : GB.crosses (fun x => x == vB) j = true then
            match walkFirstEdgeOpt (Q j hj) with
            | none => e
            | some k0 => contractEdgeMap G B k0
          else e
        else e
      -- Helper: for any `idx` crossing `vA` in `GA`, `e := contractEdgeMap G A idx` lies in `contractEdges G B`
      -- and its index `j` crosses `vB` in `GB`.
      have hcross_to_j : ∀ idx : Fin (contractEdges G A).length,
          GA.crosses (fun x => x == vA) idx = true →
          ∃ (he : contractEdgeMap G A idx ∈ contractEdges G B),
            GB.crosses (fun x => x == vB) (findFin (contractEdges G B) (contractEdgeMap G A idx) he) = true := by
        intro idx hcr
        have hGA_loop : GA.isLoop idx = false := contractShore_loopless A hloop idx
        rw [crosses_singleton_of_loopless hGA_loop] at hcr
        have hcrossA : G.crosses A (contractEdgeMap G A idx) = true :=
          (contractShore_incident_vertex_iff G A idx).mp hcr
        have hnotbothB : !(B (G.u (contractEdgeMap G A idx)) && B (G.v (contractEdgeMap G A idx))) = true := by
          unfold Multigraph.crosses at hcrossA
          change !((!A (G.u (contractEdgeMap G A idx))) && (!A (G.v (contractEdgeMap G A idx)))) = true
          cases hu : A (G.u (contractEdgeMap G A idx)) <;> cases hv : A (G.v (contractEdgeMap G A idx)) <;> simp_all
        have he : contractEdgeMap G A idx ∈ contractEdges G B :=
          List.mem_filter.mpr ⟨mem_finRange _, hnotbothB⟩
        refine ⟨he, ?_⟩
        let j := findFin (contractEdges G B) (contractEdgeMap G A idx) he
        have hj_eq : contractEdgeMap G B j = contractEdgeMap G A idx := getElem_findFin _ _ _
        have hGB_loop : GB.isLoop j = false := contractShore_loopless B hloop j
        rw [crosses_singleton_of_loopless hGB_loop]
        apply (contractShore_incident_vertex_iff G B j).mpr
        rw [hj_eq, crosses_compl G A]
        exact hcrossA
      -- Characterize `firstEdge idx` on crossing indices: either `e` (crossing `A`, incident to `s`)
      -- or an edge `f ∈ qEdges j` (both endpoints in `A`, incident to `s`).
      have hfirst_spec : ∀ idx : Fin (contractEdges G A).length,
          GA.crosses (fun x => x == vA) idx = true →
          G.crosses (fun x => x == s) (firstEdge idx) = true ∧
          ((firstEdge idx = contractEdgeMap G A idx ∧ G.crosses A (firstEdge idx) = true) ∨
           (∃ j : Fin (contractEdges G B).length,
              contractEdgeMap G B j = contractEdgeMap G A idx ∧
              firstEdge idx ∈ qEdges j ∧
              A (G.u (firstEdge idx)) = true ∧ A (G.v (firstEdge idx)) = true)) := by
        intro idx hcr
        have ⟨he, hj⟩ := hcross_to_j idx hcr
        let e := contractEdgeMap G A idx
        let j := findFin (contractEdges G B) e he
        have hj_eq : contractEdgeMap G B j = e := getElem_findFin _ _ _
        have hcrossA : G.crosses A e = true := by
          have hGA_loop := contractShore_loopless A hloop idx
          rw [crosses_singleton_of_loopless hGA_loop] at hcr
          exact (contractShore_incident_vertex_iff G A idx).mp hcr
        have hfe_def : firstEdge idx =
            match walkFirstEdgeOpt (Q j hj) with
            | none => e
            | some k0 => contractEdgeMap G B k0 := by
          dsimp only [firstEdge, e, j]
          simp only [he, hj, ↓reduceDIte]
        rw [hfe_def]
        cases walkFirstEdgeOpt_spec (Q j hj) with
        | inl hnil =>
          have ⟨hnone, hsB_eq⟩ := hnil
          rw [hnone]
          have hGB_loop : GB.isLoop j = false := contractShore_loopless B hloop j
          have hj_inc : isIncident GB vB j = true := by
            rwa [← crosses_singleton_of_loopless hGB_loop]
          have hlink_j : GB.isLink j vB sB := by
            rw [hsB_eq]
            change GB.isLink j vB (otherEndpoint GB vB j)
            exact isLink_otherEndpoint hj_inc
          have hinc_s : isIncident G s e = true := by
            dsimp only [GB] at hlink_j
            unfold Multigraph.isLink contractShore at hlink_j
            change (contractProj B (G.u (contractEdgeMap G B j)) = vB ∧
                    contractProj B (G.v (contractEdgeMap G B j)) = sB) ∨
                   (contractProj B (G.u (contractEdgeMap G B j)) = sB ∧
                    contractProj B (G.v (contractEdgeMap G B j)) = vB) at hlink_j
            rw [hj_eq] at hlink_j
            cases hlink_j with
            | inl h0 =>
              have hBv : B (G.v e) = false := by
                cases hv : B (G.v e)
                · rfl
                · exact absurd ((contractProj_of_mem B hv).symm.trans h0.2) hsB_ne.symm
              have hveq : G.v e = s := contractProj_inj_outside B hBv hBs h0.2
              unfold isIncident; rw [hveq, beq_self_eq_true]; simp
            | inr h0 =>
              have hBu : B (G.u e) = false := by
                cases hu : B (G.u e)
                · rfl
                · exact absurd ((contractProj_of_mem B hu).symm.trans h0.1) hsB_ne.symm
              have hueq : G.u e = s := contractProj_inj_outside B hBu hBs h0.1
              unfold isIncident; rw [hueq, beq_self_eq_true]; rfl
          refine ⟨by rw [crosses_singleton_of_loopless (hloop e)]; exact hinc_s,
                  Or.inl ⟨rfl, hcrossA⟩⟩
        | inr hcons =>
          have ⟨k0, hsome, hk0_mem, _, _, hlink0⟩ := hcons
          rw [hsome]
          let f := contractEdgeMap G B k0
          have hf_mem_q : f ∈ qEdges j := by
            dsimp only [qEdges, j, e]
            simp only [hj, ↓reduceDIte]
            exact List.mem_map.mpr ⟨k0, hk0_mem, rfl⟩
          have ⟨hAu_f, hAv_f⟩ := hqEdges_in_A j f hf_mem_q
          have hBu_f : B (G.u f) = false := by simp [B, setCompl, hAu_f]
          have hBv_f : B (G.v f) = false := by simp [B, setCompl, hAv_f]
          have hinc_s : isIncident G s f = true := by
            dsimp only [GB] at hlink0
            unfold Multigraph.isLink contractShore at hlink0
            cases hlink0 with
            | inl h0 =>
              have hueq : G.u f = s := contractProj_inj_outside B hBu_f hBs h0.1
              unfold isIncident; rw [hueq, beq_self_eq_true]; rfl
            | inr h0 =>
              have hveq : G.v f = s := contractProj_inj_outside B hBv_f hBs h0.2
              unfold isIncident; rw [hveq, beq_self_eq_true]; simp
          refine ⟨by rw [crosses_singleton_of_loopless (hloop f)]; exact hinc_s,
                  Or.inr ⟨j, hj_eq, hf_mem_q, hAu_f, hAv_f⟩⟩
      refine Nat.le_trans hbase ?_
      apply countP_le_of_inj_map (List.finRange _) (List.finRange m) _ _
        firstEdge (noDup_finRange _)
      · intro idx _ _; exact mem_finRange (firstEdge idx)
      · intro idx _ hidx
        have ⟨hcr, hnu⟩ := Bool.and_eq_true_iff.mp hidx
        have ⟨hcr_s, hspec⟩ := hfirst_spec idx hcr
        refine Bool.and_eq_true_iff.mpr ⟨hcr_s, ?_⟩
        cases ha : (List.finRange k).any (fun i => (H i).edges (firstEdge idx))
        · rfl
        · exfalso
          have ⟨i, _, hi⟩ := List.any_eq_true.mp ha
          change hEdges i (firstEdge idx) = true at hi
          dsimp only [hEdges] at hi
          have hnot_Ti_idx : inTiEdge i (contractEdgeMap G A idx) = false := by
            cases hti : inTiEdge i (contractEdgeMap G A idx)
            · rfl
            · exfalso
              have ⟨idx', heq', hT'⟩ := (hinTiEdge_iff i _).mp hti
              have hieq : idx' = idx := contractEdgeMap_inj G A heq'
              subst idx'
              have hany : (List.finRange k).any (fun c => (T' c).edges idx) = true :=
                List.any_eq_true.mpr ⟨i, mem_finRange i, hT'⟩
              rw [hany] at hnu; cases hnu
          cases hspec with
          | inl hnil =>
            have ⟨hfeq, hcrA⟩ := hnil
            rw [hfeq] at hi hcrA
            cases Bool.or_eq_true_iff.mp hi with
            | inl hTi => rw [hnot_Ti_idx] at hTi; cases hTi
            | inr hQ_any =>
              have ⟨j1, _, hj1⟩ := List.any_eq_true.mp hQ_any
              have ⟨_, he1_q⟩ := Bool.and_eq_true_iff.mp hj1
              have ⟨e', hm', heq'⟩ := List.any_eq_true.mp he1_q
              have ⟨hAu, hAv⟩ := hqEdges_in_A j1 (contractEdgeMap G A idx) (beq_iff_eq.mp heq' ▸ hm')
              unfold Multigraph.crosses at hcrA
              rw [hAu, hAv] at hcrA; cases hcrA
          | inr hcons =>
            have ⟨j, hj_eq, hf_q, hAu_f, hAv_f⟩ := hcons
            cases Bool.or_eq_true_iff.mp hi with
            | inl hTi => exact hTi_not_A i (firstEdge idx) hTi ⟨hAu_f, hAv_f⟩
            | inr hQ_any =>
              have ⟨j1, _, hj1⟩ := List.any_eq_true.mp hQ_any
              have ⟨hj1_Ti, he1_q⟩ := Bool.and_eq_true_iff.mp hj1
              have ⟨e', hm', heq'⟩ := List.any_eq_true.mp he1_q
              have hf_q1 : firstEdge idx ∈ qEdges j1 := beq_iff_eq.mp heq' ▸ hm'
              by_cases hjeq : j1 = j
              · subst hjeq
                rw [hj_eq, hnot_Ti_idx] at hj1_Ti; cases hj1_Ti
              · exact hqEdges_disj j1 j hjeq (firstEdge idx) hf_q1 hf_q
      · intro idx1 _ idx2 _ h1p h2p hfeq
        have hcr1 := (Bool.and_eq_true_iff.mp h1p).1
        have hcr2 := (Bool.and_eq_true_iff.mp h2p).1
        have hsp1 := (hfirst_spec idx1 hcr1).2
        have hsp2 := (hfirst_spec idx2 hcr2).2
        cases hsp1 with
        | inl h1n =>
          cases hsp2 with
          | inl h2n =>
            exact contractEdgeMap_inj G A (h1n.1.symm.trans (hfeq.trans h2n.1))
          | inr h2c =>
            exfalso
            have ⟨_, _, _, hAu, hAv⟩ := h2c
            rw [← hfeq] at hAu hAv
            have hcrA := h1n.2
            unfold Multigraph.crosses at hcrA
            rw [hAu, hAv] at hcrA; cases hcrA
        | inr h1c =>
          cases hsp2 with
          | inl h2n =>
            exfalso
            have ⟨_, _, _, hAu, hAv⟩ := h1c
            rw [hfeq] at hAu hAv
            have hcrA := h2n.2
            unfold Multigraph.crosses at hcrA
            rw [hAu, hAv] at hcrA; cases hcrA
          | inr h2c =>
            have ⟨j1, hj1_eq, hf1_q, _, _⟩ := h1c
            have ⟨j2, hj2_eq, hf2_q, _, _⟩ := h2c
            have hjeq : j1 = j2 := by
              apply Classical.byContradiction
              intro hne
              exact hqEdges_disj j1 j2 hne (firstEdge idx1) hf1_q (hfeq ▸ hf2_q)
            subst hjeq
            exact contractEdgeMap_inj G A (hj1_eq.symm.trans hj2_eq)
  exact h.noPack (tightPacking_of_edgeDisjoint_connected H hH_conn hH_S hH_disj hH_unused)

/-- Full Lemma 2.1(1)–(2) structural theorem for `IsMinCounterexampleBC` (using `OddSplitting` directly). -/
theorem minCE_structure {k L n m : Nat} {G : Multigraph n m} {S : Fin n → Bool}
    (hk : 3 ≤ k) (hL : 2 * k - 2 ≤ L)
    (h : IsMinCounterexampleBC k L G S) :
    MinCEStructure k L G S where
  three_le_S := minCE_three_le_S_bc (by omega) hL h
  loopless := minCE_loopless_bc h
  connected := minCE_connected_bc (by omega) h
  edgeCritical := minCE_edgeCritical_bc (by omega) hL h
  deg3 := minCE_deg3_bc hk hL h
  distNeighbors := fun _ hwS _ _ _ _ hne hl1 hl2 =>
    minCE_distNeighbors_bc hk hL h hwS hne hl1 hl2
  noTrivialTight := fun X h1 hcut => by
    have hpos : 0 < setCard X := by
      have ⟨s, hs⟩ := (setCard_pos_iff (setInter X S)).mp (by omega)
      exact (setCard_pos_iff X).mpr ⟨s, (Bool.and_eq_true_iff.mp hs).1⟩
    by_cases h2 : 2 ≤ setCard X
    · exact False.elim (minCE_no_singleton_shore_bc (by omega) hL h X h1 h2 hcut)
    · omega

/-! ## Section 3: Abstract Root & Child Atom Interfaces (WS2 ↔ WS3/WS4 Contract) -/

inductive AdjReach {n' : Nat} (adj : Fin n' → Fin n' → Prop) : Fin n' → Fin n' → Prop where
  | refl (x : Fin n') : AdjReach adj x x
  | step {x y z : Fin n'} : adj x y → AdjReach adj y z → AdjReach adj x z

def TrimGraphConnected (n' : Nat) (adj : Fin n' → Fin n' → Prop) : Prop :=
  0 < n' ∧ ∀ x y : Fin n', AdjReach adj x y

/-- Abstract Case 1 (Root Atom) loopless rank-≤3 multihypergraph on `n' ≥ 3` vertices. -/
structure RootAtomInstance (L n' M : Nat) where
  inc : Fin M → Fin n' → Bool
  inc_card : ∀ h : Fin M, setCard (inc h) = 2 ∨ setCard (inc h) = 3
  cut_ge : ∀ Z : Fin n' → Bool, NonemptySet Z → NonemptySet (setCompl Z) →
    L ≤ (List.finRange M).countP (fun h =>
      (List.finRange n').any (fun x => inc h x && Z x) &&
      (List.finRange n').any (fun y => inc h y && !Z y))

structure RootAtomSolution (k L n' M : Nat) (inst : RootAtomInstance L n' M) where
  assign : Fin M → Option (Fin k × Fin n' × Fin n')
  valid : ∀ h i a b, assign h = some (i, a, b) →
    a ≠ b ∧ inst.inc h a = true ∧ inst.inc h b = true
  connected : ∀ i : Fin k, TrimGraphConnected n' (fun a b =>
    ∃ h : Fin M, assign h = some (i, a, b) ∨ assign h = some (i, b, a))
  tight_bound : ∀ v : Fin n',
    (List.finRange M).countP (fun h => inst.inc h v) = L →
    (List.finRange M).countP (fun h =>
      match assign h with
      | some (_, a, b) => (a == v) || (b == v)
      | none => false) ≤ L - (k - 2)

/-- Disjoint classification of the active hyperedge ground set `E^* = H_0^(3) ⊔ H_0^(2) ⊔ I_0^(3) ⊔ Q`. -/
inductive AtomEdgeKind (k : Nat) where
  | h0_3 : AtomEdgeKind k
  | h0_2 : AtomEdgeKind k
  | i0_3 : AtomEdgeKind k
  | qEdge (color : Fin k) : AtomEdgeKind k
  deriving DecidableEq

def AtomEdgeKind.isH0Plus {k : Nat} : AtomEdgeKind k → Bool
  | .h0_3 | .h0_2 | .i0_3 => true
  | .qEdge _ => false

def AtomEdgeKind.isQEdge {k : Nat} : AtomEdgeKind k → Bool
  | .qEdge _ => true
  | _ => false

def atomEdgeCrosses {k n' M : Nat} (inc : Fin M → Fin n' → Bool) (kind : Fin M → AtomEdgeKind k)
    (Z : Fin n' → Bool) (h : Fin M) : Bool :=
  match kind h with
  | .h0_3 | .h0_2 =>
      (List.finRange n').any (fun x => inc h x && Z x) &&
      (List.finRange n').any (fun y => inc h y && !Z y)
  | .i0_3 | .qEdge _ =>
      (List.finRange n').any (fun x => inc h x && Z x)

def atomCutSize {k n' M : Nat} (inc : Fin M → Fin n' → Bool) (kind : Fin M → AtomEdgeKind k)
    (b2UsedAt : Fin k → Fin n' → Nat) (b2FreeAt : Fin n' → Nat)
    (Z : Fin n' → Bool) : Nat :=
  (List.finRange M).countP (atomEdgeCrosses inc kind Z) +
  listSum (List.finRange n') (fun v =>
    if Z v then b2FreeAt v + listSum (List.finRange k) (fun i => b2UsedAt i v) else 0)

/-- Abstract Case 2 (Tight-Cut-Free Child Atom) on `P = S' ⊔ {t_0}` (`n' = |S'| ≥ 2`). -/
structure ChildAtomInstance (k L n' M : Nat) where
  inc : Fin M → Fin n' → Bool
  kind : Fin M → AtomEdgeKind k
  b2UsedAt : Fin k → Fin n' → Nat
  b2FreeAt : Fin n' → Nat
  inc_card : ∀ h : Fin M,
    setCard (inc h) = match kind h with | .h0_3 => 3 | _ => 2
  deg_t0_eq :
    listSum (List.finRange n') (fun v =>
      b2FreeAt v + listSum (List.finRange k) (fun i => b2UsedAt i v)) +
    (List.finRange M).countP (fun h => match kind h with | .i0_3 | .qEdge _ => true | _ => false) = L
  unused_t0_ge :
    k - 2 ≤ listSum (List.finRange n') b2FreeAt +
      (List.finRange M).countP (fun h => match kind h with | .i0_3 => true | _ => false)
  color_used_pos : ∀ i : Fin k,
    1 ≤ listSum (List.finRange n') (fun v => b2UsedAt i v) +
      (List.finRange M).countP (fun h => kind h == .qEdge i)
  cut_ge : ∀ Z : Fin n' → Bool, NonemptySet Z →
    L ≤ atomCutSize inc kind b2UsedAt b2FreeAt Z
  tight_cut_free : ∀ Z : Fin n' → Bool,
    2 ≤ setCard Z → setCard Z ≤ n' - 1 →
    L + 1 ≤ atomCutSize inc kind b2UsedAt b2FreeAt Z

def ChildAtomInstance.vertexDeg {k L n' M : Nat} (inst : ChildAtomInstance k L n' M) (v : Fin n') : Nat :=
  atomCutSize inst.inc inst.kind inst.b2UsedAt inst.b2FreeAt (fun x => x == v)

def ChildAtomInstance.bUsed {k L n' M : Nat} (inst : ChildAtomInstance k L n' M) (v : Fin n') : Nat :=
  listSum (List.finRange k) (fun i => inst.b2UsedAt i v)

def ChildAtomInstance.totalQ {k L n' M : Nat} (inst : ChildAtomInstance k L n' M) (v : Fin n') : Nat :=
  (List.finRange M).countP (fun h => (inst.kind h).isQEdge && inst.inc h v)

def trimUsedH0 {k L n' M : Nat} (inst : ChildAtomInstance k L n' M)
    (assign : Fin M → Option (Fin k × Fin n' × Fin n')) (v : Fin n') : Nat :=
  (List.finRange M).countP (fun h =>
    (inst.kind h).isH0Plus &&
    match assign h with
    | some (_, a, b) => (a == v) || (b == v)
    | none => false)

def usedQ {k L n' M : Nat} (inst : ChildAtomInstance k L n' M)
    (assign : Fin M → Option (Fin k × Fin n' × Fin n')) (v : Fin n') : Nat :=
  (List.finRange M).countP (fun h =>
    (inst.kind h).isQEdge && inst.inc h v && (assign h).isSome)

def attachCount {k L n' M : Nat} (inst : ChildAtomInstance k L n' M)
    (assign : Fin M → Option (Fin k × Fin n' × Fin n'))
    (attach : Fin M → Option (Fin n')) (v : Fin n') : Nat :=
  (List.finRange M).countP (fun h =>
    (inst.kind h).isQEdge && (assign h).isNone && (attach h == some v))

/-- Solution produced by WS3/WS4 for `n' ≥ 3` child atoms (prior to Eulerian orientation of `U_ext`). -/
structure ChildAtomSolution (k L n' M : Nat) (inst : ChildAtomInstance k L n' M) where
  assign : Fin M → Option (Fin k × Fin n' × Fin n')
  valid : ∀ h i a b, assign h = some (i, a, b) →
    a ≠ b ∧ inst.inc h a = true ∧ inst.inc h b = true ∧
    (∀ j : Fin k, inst.kind h = .qEdge j → i = j)
  connected : ∀ i : Fin k, TrimGraphConnected n' (fun a b =>
    ∃ h : Fin M, assign h = some (i, a, b) ∨ assign h = some (i, b, a))
  tight_bound : ∀ v : Fin n',
    inst.vertexDeg v = L →
    inst.bUsed v + trimUsedH0 inst assign v + usedQ inst assign v +
      (inst.totalQ v - usedQ inst assign v + 1) / 2 ≤ L - (k - 2)

/-- Complete realization plan (both `n' = 2` Lemma 3.4 and oriented `n' ≥ 3` Lemma 3.7). -/
structure ChildAtomPlan (k L n' M : Nat) (inst : ChildAtomInstance k L n' M) where
  assign : Fin M → Option (Fin k × Fin n' × Fin n')
  attach : Fin M → Option (Fin n')
  valid_assign : ∀ h i a b, assign h = some (i, a, b) →
    a ≠ b ∧ inst.inc h a = true ∧ inst.inc h b = true ∧
    (∀ j : Fin k, inst.kind h = .qEdge j → i = j)
  valid_attach : ∀ h j, inst.kind h = .qEdge j → assign h = none →
    ∃ x : Fin n', attach h = some x ∧ inst.inc h x = true
  connected : ∀ i : Fin k, TrimGraphConnected n' (fun a b =>
    ∃ h : Fin M, assign h = some (i, a, b) ∨ assign h = some (i, b, a))
  unused_bound : ∀ v : Fin n',
    inst.vertexDeg v = L →
    inst.bUsed v + trimUsedH0 inst assign v + usedQ inst assign v +
      attachCount inst assign attach v ≤ L - (k - 2)

/-! ## Section 4: Concrete Shore Extraction, Boundary Coloring, and Atom Constructions -/

/-- A nontrivial tight `L`-cut shore: `|A ∩ S| ≥ 2`, `|Aᶜ ∩ S| ≥ 2`, and `|δ_G(A)| = L`. -/
def IsNontrivialTightCut {n m : Nat} (G : Multigraph n m) (S : Fin n → Bool) (L : Nat)
    (A : Fin n → Bool) : Prop :=
  2 ≤ setCard (setInter A S) ∧ 2 ≤ setCard (setInter (setCompl A) S) ∧ G.cutSize A = L

/-- Boolean adjacency test: some edge of `G` links `w` and `u`. -/
def adjLink {n m : Nat} (G : Multigraph n m) (w u : Fin n) : Bool :=
  (List.finRange m).any (fun e => ((G.u e == w) && (G.v e == u)) || ((G.u e == u) && (G.v e == w)))

theorem adjLink_iff {n m : Nat} (G : Multigraph n m) (w u : Fin n) :
    adjLink G w u = true ↔ ∃ e : Fin m, G.isLink e w u := by
  unfold adjLink Multigraph.isLink
  simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  exact ⟨fun ⟨e, _, h⟩ => ⟨e, h⟩, fun ⟨e, h⟩ => ⟨e, mem_finRange e, h⟩⟩

/-- Indicator of edges in `G` crossing `A` that are used by tree `T_B` in `G / A`. -/
def cutEdgesOfTree {n m : Nat} (G : Multigraph n m) (A : Fin n → Bool)
    (T_B : Subgraph (contractShore G A)) (e : Fin m) : Bool :=
  G.crosses A e &&
  (List.finRange (contractEdges G A).length).any
    (fun idx => (contractEdgeMap G A idx == e) && T_B.edges idx)

theorem cutEdgesOfTree_iff {n m : Nat} (G : Multigraph n m) (A : Fin n → Bool)
    (T_B : Subgraph (contractShore G A)) (e : Fin m) :
    cutEdgesOfTree G A T_B e = true ↔
      G.crosses A e = true ∧
      ∃ idx : Fin (contractEdges G A).length, contractEdgeMap G A idx = e ∧ T_B.edges idx = true := by
  unfold cutEdgesOfTree
  simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq]
  constructor
  · intro ⟨hcr, idx, _, heq, hed⟩; exact ⟨hcr, idx, heq, hed⟩
  · intro ⟨hcr, idx, heq, hed⟩; exact ⟨hcr, idx, mem_finRange idx, heq, hed⟩

theorem cutEdgesOfTree_of_idx {n m : Nat} (G : Multigraph n m) (A : Fin n → Bool)
    (T_B : Subgraph (contractShore G A)) (idx : Fin (contractEdges G A).length)
    (hcr : G.crosses A (contractEdgeMap G A idx) = true) :
    cutEdgesOfTree G A T_B (contractEdgeMap G A idx) = T_B.edges idx := by
  cases h1 : cutEdgesOfTree G A T_B (contractEdgeMap G A idx) <;> cases h2 : T_B.edges idx
  · rfl
  · have h := (cutEdgesOfTree_iff G A T_B (contractEdgeMap G A idx)).mpr ⟨hcr, idx, rfl, h2⟩
    rw [h1] at h; cases h
  · have ⟨_, idx', heq', hT'⟩ := (cutEdgesOfTree_iff G A T_B (contractEdgeMap G A idx)).mp h1
    have := contractEdgeMap_inj G A heq'
    subst this; rw [h2] at hT'; cases hT'
  · rfl

private def bdryColorAux {n m k : Nat} (G : Multigraph n m) (A : Fin n → Bool)
    (TB : Fin k → Subgraph (contractShore G A)) (e : Fin m) : List (Fin k) → Option (Fin k)
  | [] => none
  | i :: rest => if cutEdgesOfTree G A (TB i) e then some i else bdryColorAux G A TB e rest

/-- Boundary color of edge `e`: `some i` if `e ∈ δ_G(A)` belongs to `TB i`, else `none`. -/
def bdryColor {n m k : Nat} (G : Multigraph n m) (A : Fin n → Bool)
    (TB : Fin k → Subgraph (contractShore G A)) (e : Fin m) : Option (Fin k) :=
  bdryColorAux G A TB e (List.finRange k)

private theorem bdryColorAux_none_iff {n m k : Nat} (G : Multigraph n m) (A : Fin n → Bool)
    (TB : Fin k → Subgraph (contractShore G A)) (e : Fin m) :
    ∀ l : List (Fin k), bdryColorAux G A TB e l = none ↔
      ∀ i ∈ l, cutEdgesOfTree G A (TB i) e = false
  | [] => by simp [bdryColorAux]
  | a :: rest => by
    unfold bdryColorAux
    cases ha : cutEdgesOfTree G A (TB a) e
    · simp only [Bool.false_eq_true, ↓reduceIte, bdryColorAux_none_iff G A TB e rest]
      constructor
      · intro h i hi
        cases hi with
        | head => exact ha
        | tail _ hm => exact h i hm
      · intro h i hi; exact h i (List.Mem.tail _ hi)
    · simp only [↓reduceIte]
      constructor
      · intro h; cases h
      · intro h; have := h a (List.Mem.head _); rw [ha] at this; cases this

private theorem bdryColorAux_some_of_mem {n m k : Nat} (G : Multigraph n m) (A : Fin n → Bool)
    (TB : Fin k → Subgraph (contractShore G A)) (e : Fin m)
    (huniq : ∀ i j : Fin k, cutEdgesOfTree G A (TB i) e = true →
      cutEdgesOfTree G A (TB j) e = true → i = j) :
    ∀ (l : List (Fin k)) (i : Fin k), i ∈ l →
      (bdryColorAux G A TB e l = some i ↔ cutEdgesOfTree G A (TB i) e = true)
  | [], _, hm => absurd hm (by simp)
  | a :: rest, i, hm => by
    unfold bdryColorAux
    cases ha : cutEdgesOfTree G A (TB a) e
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hm with
      | head =>
        constructor
        · intro hs
          exfalso
          have hsound : ∀ (l' : List (Fin k)) (c : Fin k),
              bdryColorAux G A TB e l' = some c → cutEdgesOfTree G A (TB c) e = true := by
            intro l'
            induction l' with
            | nil => intro _ h; cases h
            | cons b tl ih =>
              intro c hc
              unfold bdryColorAux at hc
              cases hb : cutEdgesOfTree G A (TB b) e
              · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hc; exact ih c hc
              · simp only [hb, ↓reduceIte] at hc
                cases hc
                exact hb
          have htr := hsound rest a hs
          rw [ha] at htr; cases htr
        · intro htr; rw [ha] at htr; cases htr
      | tail _ hmr => exact bdryColorAux_some_of_mem G A TB e huniq rest i hmr
    · simp only [↓reduceIte]
      constructor
      · intro h; cases h; exact ha
      · intro hi; exact congrArg some (huniq a i ha hi)

theorem cutEdgesOfTree_uniq {n m k : Nat} {G : Multigraph n m} {A : Fin n → Bool}
    {TB : Fin k → Subgraph (contractShore G A)}
    (hTB_disj : ∀ i j, i ≠ j → ∀ idx, (TB i).edges idx = true → (TB j).edges idx = false)
    (e : Fin m) (i j : Fin k)
    (hi : cutEdgesOfTree G A (TB i) e = true) (hj : cutEdgesOfTree G A (TB j) e = true) :
    i = j := by
  apply Classical.byContradiction
  intro hij
  have ⟨_, idx1, heq1, hT1⟩ := (cutEdgesOfTree_iff G A (TB i) e).mp hi
  have ⟨_, idx2, heq2, hT2⟩ := (cutEdgesOfTree_iff G A (TB j) e).mp hj
  have hidx : idx1 = idx2 := contractEdgeMap_inj G A (heq1.trans heq2.symm)
  subst idx2
  have hfalse := hTB_disj i j hij idx1 hT1
  rw [hfalse] at hT2; cases hT2

theorem bdryColor_eq_none_iff {n m k : Nat} (G : Multigraph n m) (A : Fin n → Bool)
    (TB : Fin k → Subgraph (contractShore G A)) (e : Fin m) :
    bdryColor G A TB e = none ↔ ∀ i : Fin k, cutEdgesOfTree G A (TB i) e = false := by
  unfold bdryColor
  rw [bdryColorAux_none_iff]
  exact ⟨fun h i => h i (mem_finRange i), fun h i _ => h i⟩

theorem bdryColor_eq_some_iff {n m k : Nat} (G : Multigraph n m) (A : Fin n → Bool)
    {TB : Fin k → Subgraph (contractShore G A)}
    (hTB_disj : ∀ i j, i ≠ j → ∀ idx, (TB i).edges idx = true → (TB j).edges idx = false)
    (e : Fin m) (i : Fin k) :
    bdryColor G A TB e = some i ↔ cutEdgesOfTree G A (TB i) e = true :=
  bdryColorAux_some_of_mem G A TB e (cutEdgesOfTree_uniq hTB_disj e) (List.finRange k) i (mem_finRange i)

/-- Active hyperedge ground set `E^* = H_0^(2) ⊔ H_0^(3) ⊔ I_0^(3) ⊔ Q` indexed without dummy padding. -/
def activeAtomEdges {n m : Nat} (G : Multigraph n m) (S A : Fin n → Bool) :
    List (Sum (Fin m) (Fin n)) :=
  ((List.finRange m).filter (fun e => setInter A S (G.u e) && setInter A S (G.v e))).map Sum.inl ++
  ((List.finRange n).filter (fun w => A w && !S w)).map Sum.inr

theorem noDup_activeAtomEdges {n m : Nat} (G : Multigraph n m) (S A : Fin n → Bool) :
    NoDup (activeAtomEdges G S A) := by
  unfold activeAtomEdges
  apply noDup_append
  · exact noDup_map_of_inj (fun _ _ h => by cases h; rfl) (noDup_filter _ (noDup_finRange m))
  · exact noDup_map_of_inj (fun _ _ h => by cases h; rfl) (noDup_filter _ (noDup_finRange n))
  · intro x hx hy
    have ⟨_, _, hx'⟩ := List.mem_map.mp hx
    have ⟨_, _, hy'⟩ := List.mem_map.mp hy
    rw [← hx'] at hy'; cases hy'

/-! ### Minimal Nontrivial Shore Properties (Generalized from Claim A to Arbitrary `L`) -/

theorem minCE_no_nontrivial_indep {k L n m : Nat} {G : Multigraph n m} {S : Fin n → Bool}
    (hst : MinCEStructure k L G S)
    (hno : ¬ ∃ A, IsNontrivialTightCut G S L A) :
    ∀ e : Fin m, S (G.u e) = true ∨ S (G.v e) = true := by
  intro e
  have ⟨X, hX, hcross, hcut⟩ := hst.edgeCritical e
  have h1_pos : 0 < setCard (setInter X S) := by
    have ⟨s, hSs, hXs⟩ := hX.1
    exact (setCard_pos_iff (setInter X S)).mpr ⟨s, by simp [setInter, hXs, hSs]⟩
  have h2_pos : 0 < setCard (setInter (setCompl X) S) := by
    have ⟨t, hSt, hXt⟩ := hX.2
    exact (setCard_pos_iff (setInter (setCompl X) S)).mpr ⟨t, by simp [setInter, setCompl, hXt, hSt]⟩
  have hsingleton_hits : ∀ Y : Fin n → Bool,
      setCard (setInter Y S) = 1 → G.cutSize Y = L → G.crosses Y e = true →
      S (G.u e) = true ∨ S (G.v e) = true := by
    intro Y hY1 hYcut hYcross
    have hY_eq1 : setCard Y = 1 := hst.noTrivialTight Y hY1 hYcut
    have ⟨s, hs_iff⟩ := (setCard_eq_one_iff_bc Y).mp hY_eq1
    have ⟨s', hs'⟩ := (setCard_pos_iff (setInter Y S)).mp (by omega)
    have ⟨hYs', hSs'⟩ := Bool.and_eq_true_iff.mp hs'
    have hSs : S s = true := ((hs_iff s').mp hYs') ▸ hSs'
    unfold Multigraph.crosses at hYcross
    cases hYu : Y (G.u e)
    · cases hYv : Y (G.v e)
      · simp [hYu, hYv] at hYcross
      · exact Or.inr (((hs_iff (G.v e)).mp hYv).symm ▸ hSs)
    · exact Or.inl (((hs_iff (G.u e)).mp hYu).symm ▸ hSs)
  by_cases hX2 : 2 ≤ setCard (setInter X S)
  · by_cases hXc2 : 2 ≤ setCard (setInter (setCompl X) S)
    · exact absurd ⟨X, hX2, hXc2, hcut⟩ hno
    · exact hsingleton_hits (setCompl X) (by omega) (by rw [cutSize_compl, hcut])
        (by rw [crosses_compl]; exact hcross)
  · exact hsingleton_hits X (by omega) hcut hcross

private theorem exists_min_nat_bc {α : Type u} (P : α → Prop) (f : α → Nat)
    (hex : ∃ x, P x) : ∃ x, P x ∧ ∀ y, P y → f x ≤ f y := by
  suffices ∀ bound : Nat, (∃ x, P x ∧ f x ≤ bound) → ∃ x, P x ∧ ∀ y, P y → f x ≤ f y by
    have ⟨x0, hx0⟩ := hex
    exact this (f x0) ⟨x0, hx0, Nat.le_refl _⟩
  intro bound
  induction bound with
  | zero =>
    intro ⟨x, hx, hfx⟩
    exact ⟨x, hx, fun _ _ => by omega⟩
  | succ bound ih =>
    intro ⟨x, hx, hfx⟩
    cases Classical.em (∃ y, P y ∧ f y ≤ bound) with
    | inl hle => exact ih hle
    | inr hnot =>
      refine ⟨x, hx, fun y hy => ?_⟩
      by_cases h : f y ≤ bound
      · exact absurd ⟨y, hy, h⟩ hnot
      · omega

theorem exists_min_nontrivial_tight_cut {n m : Nat} (G : Multigraph n m) (S : Fin n → Bool) (L : Nat)
    (hex : ∃ A, IsNontrivialTightCut G S L A) :
    ∃ A, IsNontrivialTightCut G S L A ∧
      ∀ X, IsNontrivialTightCut G S L X → setCard A ≤ setCard X :=
  exists_min_nat_bc (IsNontrivialTightCut G S L) setCard hex

theorem minimal_shore_properties {k L n m : Nat} {G : Multigraph n m} {S A : Fin n → Bool}
    (hconn : TermEdgeConnAtLeast G S L) (hst : MinCEStructure k L G S)
    (hA : IsNontrivialTightCut G S L A)
    (hmin : ∀ X, IsNontrivialTightCut G S L X → setCard A ≤ setCard X) :
    (∀ e : Fin m, A (G.u e) = true → A (G.v e) = true → S (G.u e) = true ∨ S (G.v e) = true) ∧
    (∀ w : Fin n, A w = true → S w = false → G.crossEdges (fun x => x == w) (setCompl A) ≤ 1) := by
  constructor
  · -- Part 1: `A ∩ W` is independent.
    intro e hAu hAv
    cases hSu : S (G.u e)
    · cases hSv : S (G.v e)
      · exfalso
        have ⟨X0, hX0, hcross0, hcut0⟩ := hst.edgeCritical e
        have hA_term : IsTerminalCut S A := by
          have ⟨s1, hs1⟩ := (setCard_pos_iff (setInter A S)).mp (by have := hA.1; omega)
          have ⟨s2, hs2⟩ := (setCard_pos_iff (setInter (setCompl A) S)).mp (by have := hA.2.1; omega)
          have ⟨hA1, hS1⟩ := Bool.and_eq_true_iff.mp hs1
          have ⟨hA2, hS2⟩ := Bool.and_eq_true_iff.mp hs2
          exact ⟨⟨s1, hS1, hA1⟩, ⟨s2, hS2, by unfold setCompl at hA2; cases h1 : A s2 <;> simp_all⟩⟩
        have ⟨X, hX_cut, hX_cross, hInter_term, hUnion_term⟩ :
            ∃ X : Fin n → Bool, G.cutSize X = L ∧ G.crosses X e = true ∧
              IsTerminalCut S (setInter A X) ∧ IsTerminalCut S (setUnion A X) := by
          cases terminal_cut_uncrossing S A X0 hA_term hX0 with
          | inl hIU => exact ⟨X0, hcut0, hcross0, hIU.1, hIU.2⟩
          | inr hDD =>
            refine ⟨setCompl X0, by rw [cutSize_compl, hcut0],
              by rw [crosses_compl]; exact hcross0, hDD.1, ?_⟩
            have ⟨⟨s1, hS1, hD1⟩, ⟨s2, hS2, hD2⟩⟩ := (isTerminalCut_compl S (setDiff X0 A)).mpr hDD.2
            refine ⟨⟨s1, hS1, ?_⟩, ⟨s2, hS2, ?_⟩⟩
            · unfold setUnion setCompl; unfold setCompl setDiff at hD1
              cases hAs1 : A s1 <;> cases hXs1 : X0 s1 <;> simp_all
            · unfold setUnion setCompl; unfold setCompl setDiff at hD2
              cases hAs2 : A s2 <;> cases hXs2 : X0 s2 <;> simp_all
        have hsub := cut_submodularity G A X
        have hge_inter := hconn (setInter A X) hInter_term
        have hge_union := hconn (setUnion A X) hUnion_term
        have hcut_Y : G.cutSize (setInter A X) = L := by have := hA.2.2; omega
        let Y := setInter A X
        have ⟨w_in, w_out, hYin, hSin, hAout, hYout⟩ :
            ∃ w_in w_out : Fin n,
              Y w_in = true ∧ S w_in = false ∧ A w_out = true ∧ Y w_out = false := by
          unfold Multigraph.crosses at hX_cross
          cases hXu : X (G.u e) <;> cases hXv : X (G.v e)
          · simp [hXu, hXv] at hX_cross
          · exact ⟨G.v e, G.u e, by simp [Y, setInter, hAv, hXv], hSv, hAu, by simp [Y, setInter, hXu]⟩
          · exact ⟨G.u e, G.v e, by simp [Y, setInter, hAu, hXu], hSu, hAv, by simp [Y, setInter, hXv]⟩
          · simp [hXu, hXv] at hX_cross
        have hY_lt_A : setCard Y < setCard A :=
          setCard_lt (fun v hv => (Bool.and_eq_true_iff.mp hv).1) ⟨w_out, hAout, hYout⟩
        have hYc_ge2 : 2 ≤ setCard (setInter (setCompl Y) S) := by
          have hle : setCard (setInter (setCompl A) S) ≤ setCard (setInter (setCompl Y) S) := by
            apply setCard_le
            intro v hv
            have ⟨hAv', hSv'⟩ := Bool.and_eq_true_iff.mp hv
            unfold setCompl at hAv'
            have hAf : A v = false := by cases h1 : A v <;> simp_all
            simp [setInter, setCompl, Y, hAf, hSv']
          have := hA.2.1; omega
        have hYS_pos : 0 < setCard (setInter Y S) := by
          have ⟨s1, hS1, hY1⟩ := hInter_term.1
          exact (setCard_pos_iff (setInter Y S)).mpr ⟨s1, by simp [setInter, Y, hY1, hS1]⟩
        by_cases hYS2 : 2 ≤ setCard (setInter Y S)
        · have hleA := hmin Y ⟨hYS2, hYc_ge2, hcut_Y⟩; omega
        · have hYS1 : setCard (setInter Y S) = 1 := by omega
          have ⟨s1, hS1, hY1⟩ := hInter_term.1
          have hne_sw : s1 ≠ w_in := fun heq => by rw [heq, hSin] at hS1; cases hS1
          have hY_ge2 : 2 ≤ setCard Y := (setCard_ge_two_iff Y).mpr ⟨s1, w_in, hne_sw, hY1, hYin⟩
          have hY_eq1 : setCard Y = 1 := hst.noTrivialTight Y hYS1 hcut_Y
          omega
      · exact Or.inr rfl
    · exact Or.inl rfl
  · -- Part 2: every `w ∈ A \ S` has at most 1 edge to `Aᶜ`.
    intro w hAw hwS
    have hloop := hst.loopless
    have hdeg3 : cutDeg G w = 3 := hst.deg3 w hwS
    let singW : Fin n → Bool := fun x => x == w
    let A' : Fin n → Bool := setDiff A singW
    have hA'_term : IsTerminalCut S A' := by
      have ⟨s1, hs1⟩ := (setCard_pos_iff (setInter A S)).mp (by have := hA.1; omega)
      have ⟨s2, hs2⟩ := (setCard_pos_iff (setInter (setCompl A) S)).mp (by have := hA.2.1; omega)
      have ⟨hA1, hS1⟩ := Bool.and_eq_true_iff.mp hs1
      have ⟨hA2, hS2⟩ := Bool.and_eq_true_iff.mp hs2
      have hs1_ne : s1 ≠ w := fun heq => by rw [heq, hwS] at hS1; cases hS1
      have hA2f : A s2 = false := by unfold setCompl at hA2; cases h1 : A s2 <;> simp_all
      refine ⟨⟨s1, hS1, ?_⟩, ⟨s2, hS2, ?_⟩⟩
      · simp [A', setDiff, singW, hA1]; exact hs1_ne
      · simp [A', setDiff, hA2f]
    have hA'_geL : L ≤ G.cutSize A' := hconn A' hA'_term
    have hinter_eq : ∀ x : Fin n, setInter A singW x = singW x := by
      intro x; unfold setInter; dsimp only [singW]
      cases hb : (x == w)
      · simp
      · rw [beq_iff_eq.mp hb, hAw]; simp
    have hcut_inter : G.cutSize (setInter A singW) = 3 := by
      rw [cutSize_congr G hinter_eq]; exact hdeg3
    have hcross_inter : G.crossEdges (setInter A singW) A' = G.crossEdges singW A' := by
      unfold Multigraph.crossEdges Multigraph.crossesBetween
      apply countP_congr; intro e _; rw [hinter_eq (G.u e), hinter_eq (G.v e)]
    have hpart := cut_partition_add G A singW
    rw [hcut_inter, hA.2.2, hcross_inter] at hpart
    change 3 + G.cutSize A' = L + 2 * G.crossEdges singW A' at hpart
    have hdecomp : cutDeg G w = G.crossEdges singW A' + G.crossEdges singW (setCompl A) := by
      unfold cutDeg Multigraph.cutSize Multigraph.crossEdges
      suffices ∀ l : List (Fin m), (∀ e ∈ l, G.isLoop e = false) →
          l.countP (G.crosses singW) =
            l.countP (G.crossesBetween singW A') +
            l.countP (G.crossesBetween singW (setCompl A)) by
        exact this (List.finRange m) (fun e _ => hloop e)
      intro l
      induction l with
      | nil => intro _; rfl
      | cons e tl ih =>
        intro hl
        have he_nl := hl e (List.Mem.head _)
        have iht := ih (fun e' he' => hl e' (List.Mem.tail _ he'))
        simp only [countP_cons_b2n]
        have hpt : b2n (G.crosses singW e) =
            b2n (G.crossesBetween singW A' e) + b2n (G.crossesBetween singW (setCompl A) e) := by
          dsimp only [singW, A']
          unfold Multigraph.crosses Multigraph.crossesBetween setDiff setCompl
          dsimp only; unfold Multigraph.isLoop at he_nl
          cases hu : (G.u e == w) <;> cases hv : (G.v e == w)
          · cases A (G.u e) <;> cases A (G.v e) <;> rfl
          · cases A (G.u e) <;> cases A (G.v e) <;> rfl
          · cases A (G.u e) <;> cases A (G.v e) <;> rfl
          · exfalso
            rw [beq_iff_eq.mp hu, beq_iff_eq.mp hv, beq_self_eq_true] at he_nl
            cases he_nl
        omega
    change G.crossEdges singW (setCompl A) ≤ 1
    omega

/-! ### Public Degree-3 Steiner Classification & `steinerCrossEdge` -/

theorem otherEndpoint_eq_of_isLink_bc {n m : Nat} {G : Multigraph n m} {e : Fin m}
    (hloop : G.isLoop e = false) {w u : Fin n} (h : G.isLink e w u) :
    otherEndpoint G w e = u := by
  unfold otherEndpoint
  cases h with
  | inl h => simp [h.1, h.2]
  | inr h =>
    have hne : G.u e ≠ w := by
      intro heq; unfold Multigraph.isLoop at hloop
      rw [heq, h.2, beq_self_eq_true] at hloop; cases hloop
    rw [beq_eq_false_of_ne hne]; simp [h.1]

theorem steiner_three_edges_bc {n m : Nat} (G : Multigraph n m)
    (hloopless : ∀ e : Fin m, G.isLoop e = false)
    (w : Fin n) (hdeg : cutDeg G w = 3)
    (hdist : ∀ e1 e2 : Fin m, ∀ x y : Fin n,
      e1 ≠ e2 → G.isLink e1 w x → G.isLink e2 w y → x ≠ y) :
    ∃ (e1 e2 e3 : Fin m) (x1 x2 x3 : Fin n),
      e1 ≠ e2 ∧ e1 ≠ e3 ∧ e2 ≠ e3 ∧
      x1 ≠ x2 ∧ x1 ≠ x3 ∧ x2 ≠ x3 ∧
      G.isLink e1 w x1 ∧ G.isLink e2 w x2 ∧ G.isLink e3 w x3 ∧
      (∀ e : Fin m, isIncident G w e = true ↔ e = e1 ∨ e = e2 ∨ e = e3) ∧
      (∀ u : Fin n, adjLink G w u = true ↔ u = x1 ∨ u = x2 ∨ u = x3) := by
  have hlen : (incidentEdges G w).length = 3 := by
    rw [incidentEdges_length, ← cutDeg_eq_incDeg_of_loopless hloopless w, hdeg]
  have hnd : NoDup (incidentEdges G w) := noDup_incidentEdges G w
  match heq : incidentEdges G w with
  | [e1, e2, e3] =>
    rw [heq] at hnd
    cases hnd with
    | cons h1 hnd2 =>
      cases hnd2 with
      | cons h2 _ =>
        have h12 : e1 ≠ e2 := fun h => h1 (by simp [h])
        have h13 : e1 ≠ e3 := fun h => h1 (by simp [h])
        have h23 : e2 ≠ e3 := fun h => h2 (by simp [h])
        have hmem_iff : ∀ e : Fin m, isIncident G w e = true ↔ e = e1 ∨ e = e2 ∨ e = e3 := by
          intro e; rw [← mem_incidentEdges_iff, heq]; simp
        have hi1 : isIncident G w e1 = true := (hmem_iff e1).mpr (Or.inl rfl)
        have hi2 : isIncident G w e2 = true := (hmem_iff e2).mpr (Or.inr (Or.inl rfl))
        have hi3 : isIncident G w e3 = true := (hmem_iff e3).mpr (Or.inr (Or.inr rfl))
        let x1 := otherEndpoint G w e1
        let x2 := otherEndpoint G w e2
        let x3 := otherEndpoint G w e3
        have hl1 : G.isLink e1 w x1 := isLink_otherEndpoint hi1
        have hl2 : G.isLink e2 w x2 := isLink_otherEndpoint hi2
        have hl3 : G.isLink e3 w x3 := isLink_otherEndpoint hi3
        refine ⟨e1, e2, e3, x1, x2, x3, h12, h13, h23,
          hdist e1 e2 x1 x2 h12 hl1 hl2, hdist e1 e3 x1 x3 h13 hl1 hl3, hdist e2 e3 x2 x3 h23 hl2 hl3,
          hl1, hl2, hl3, hmem_iff, ?_⟩
        intro u
        rw [adjLink_iff]
        constructor
        · intro ⟨e, hlu⟩
          have hinc := isIncident_of_isLink_bc hlu
          have hou : otherEndpoint G w e = u := otherEndpoint_eq_of_isLink_bc (hloopless e) hlu
          rcases (hmem_iff e).mp hinc with rfl | rfl | rfl
          · exact Or.inl hou.symm
          · exact Or.inr (Or.inl hou.symm)
          · exact Or.inr (Or.inr hou.symm)
        · intro hu
          rcases hu with rfl | rfl | rfl
          · exact ⟨e1, hl1⟩
          · exact ⟨e2, hl2⟩
          · exact ⟨e3, hl3⟩
  | [] => rw [heq] at hlen; cases hlen
  | [_] => rw [heq] at hlen; cases hlen
  | [_, _] => rw [heq] at hlen; cases hlen
  | _ :: _ :: _ :: _ :: _ => rw [heq] at hlen; cases hlen

theorem steiner_classify_bc {n m : Nat} (G : Multigraph n m) (S A : Fin n → Bool)
    (hloopless : ∀ e : Fin m, G.isLoop e = false)
    (hdeg3 : ∀ w : Fin n, S w = false → cutDeg G w = 3)
    (hdist : ∀ w : Fin n, S w = false →
      ∀ e1 e2 : Fin m, ∀ x y : Fin n,
        e1 ≠ e2 → G.isLink e1 w x → G.isLink e2 w y → x ≠ y)
    (hA_indep : ∀ e : Fin m, A (G.u e) = true → A (G.v e) = true →
      S (G.u e) = true ∨ S (G.v e) = true)
    (hA_bdry : ∀ w : Fin n, A w = true → S w = false →
      G.crossEdges (fun x => x == w) (setCompl A) ≤ 1)
    (w : Fin n) (hAw : A w = true) (hSw : S w = false) :
    (∃ (e1 e2 e3 : Fin m) (x1 x2 x3 : Fin n),
      e1 ≠ e2 ∧ e1 ≠ e3 ∧ e2 ≠ e3 ∧
      x1 ≠ x2 ∧ x1 ≠ x3 ∧ x2 ≠ x3 ∧
      G.isLink e1 w x1 ∧ G.isLink e2 w x2 ∧ G.isLink e3 w x3 ∧
      setInter A S x1 = true ∧ setInter A S x2 = true ∧ setInter A S x3 = true ∧
      (∀ e : Fin m, isIncident G w e = true ↔ e = e1 ∨ e = e2 ∨ e = e3) ∧
      (∀ u : Fin n, adjLink G w u = true ↔ u = x1 ∨ u = x2 ∨ u = x3))
    ∨
    (∃ (e1 e2 eB : Fin m) (x1 x2 xB : Fin n),
      e1 ≠ e2 ∧ e1 ≠ eB ∧ e2 ≠ eB ∧
      x1 ≠ x2 ∧ x1 ≠ xB ∧ x2 ≠ xB ∧
      G.isLink e1 w x1 ∧ G.isLink e2 w x2 ∧ G.isLink eB w xB ∧
      setInter A S x1 = true ∧ setInter A S x2 = true ∧ A xB = false ∧
      (∀ e : Fin m, isIncident G w e = true ↔ e = e1 ∨ e = e2 ∨ e = eB) ∧
      (∀ u : Fin n, adjLink G w u = true ↔ u = x1 ∨ u = x2 ∨ u = xB)) := by
  have ⟨e1, e2, e3, x1, x2, x3, h12, h13, h23, hx12, hx13, hx23, hl1, hl2, hl3, hinc, hadj⟩ :=
    steiner_three_edges_bc G hloopless w (hdeg3 w hSw) (hdist w hSw)
  have hS_of_A : ∀ e x, G.isLink e w x → A x = true → setInter A S x = true := by
    intro e x hl hAx
    have hS_or : S (G.u e) = true ∨ S (G.v e) = true := by
      cases hl with
      | inl h => exact hA_indep e (h.1.symm ▸ hAw) (h.2.symm ▸ hAx)
      | inr h => exact hA_indep e (h.1.symm ▸ hAx) (h.2.symm ▸ hAw)
    have hSx : S x = true := by
      cases hl with
      | inl h => rw [h.1, h.2, hSw] at hS_or; cases hS_or with | inl c => cases c | inr s => exact s
      | inr h => rw [h.1, h.2, hSw] at hS_or; cases hS_or with | inl s => exact s | inr c => cases c
    simp [setInter, hAx, hSx]
  have hbdry := hA_bdry w hAw hSw
  have hnot2 : ∀ (ea eb : Fin m) (xa xb : Fin n),
      ea ≠ eb → G.isLink ea w xa → G.isLink eb w xb → A xa = false → A xb = false → False := by
    intro ea eb xa xb hne hla hlb hAa hAb
    have hca : G.crossesBetween (fun x => x == w) (setCompl A) ea = true := by
      rw [crossesBetween_of_isLink hla]; simp [setCompl, hAa]
    have hcb : G.crossesBetween (fun x => x == w) (setCompl A) eb = true := by
      rw [crossesBetween_of_isLink hlb]; simp [setCompl, hAb]
    have hrem := countP_remove_two (G.crossesBetween (fun x => x == w) (setCompl A))
      (noDup_finRange m) (mem_finRange ea) (mem_finRange eb) hne
    rw [hca, hcb] at hrem
    change _ + 1 + 1 = G.crossEdges (fun x => x == w) (setCompl A) at hrem
    omega
  cases hA1 : A x1 <;> cases hA2 : A x2 <;> cases hA3 : A x3
  · exact False.elim (hnot2 e1 e2 x1 x2 h12 hl1 hl2 hA1 hA2)
  · exact False.elim (hnot2 e1 e2 x1 x2 h12 hl1 hl2 hA1 hA2)
  · exact False.elim (hnot2 e1 e3 x1 x3 h13 hl1 hl3 hA1 hA3)
  · exact Or.inr ⟨e2, e3, e1, x2, x3, x1, h23, h12.symm, h13.symm, hx23, hx12.symm, hx13.symm,
      hl2, hl3, hl1, hS_of_A e2 x2 hl2 hA2, hS_of_A e3 x3 hl3 hA3, hA1,
      fun e => by
        rw [hinc e]
        constructor
        · intro h; rcases h with rfl | rfl | rfl
          · exact Or.inr (Or.inr rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
        · intro h; rcases h with rfl | rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · exact Or.inl rfl,
      fun u => by
        rw [hadj u]
        constructor
        · intro h; rcases h with rfl | rfl | rfl
          · exact Or.inr (Or.inr rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
        · intro h; rcases h with rfl | rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · exact Or.inl rfl⟩
  · exact False.elim (hnot2 e2 e3 x2 x3 h23 hl2 hl3 hA2 hA3)
  · exact Or.inr ⟨e1, e3, e2, x1, x3, x2, h13, h12, h23.symm, hx13, hx12, hx23.symm,
      hl1, hl3, hl2, hS_of_A e1 x1 hl1 hA1, hS_of_A e3 x3 hl3 hA3, hA2,
      fun e => by
        rw [hinc e]
        constructor
        · intro h; rcases h with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inr rfl)
          · exact Or.inr (Or.inl rfl)
        · intro h; rcases h with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inr rfl)
          · exact Or.inr (Or.inl rfl),
      fun u => by
        rw [hadj u]
        constructor
        · intro h; rcases h with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inr rfl)
          · exact Or.inr (Or.inl rfl)
        · intro h; rcases h with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inr rfl)
          · exact Or.inr (Or.inl rfl)⟩
  · exact Or.inr ⟨e1, e2, e3, x1, x2, x3, h12, h13, h23, hx12, hx13, hx23,
      hl1, hl2, hl3, hS_of_A e1 x1 hl1 hA1, hS_of_A e2 x2 hl2 hA2, hA3, hinc, hadj⟩
  · exact Or.inl ⟨e1, e2, e3, x1, x2, x3, h12, h13, h23, hx12, hx13, hx23,
      hl1, hl2, hl3, hS_of_A e1 x1 hl1 hA1, hS_of_A e2 x2 hl2 hA2, hS_of_A e3 x3 hl3 hA3, hinc, hadj⟩

private def steinerCrossEdgeAux {n m : Nat} (G : Multigraph n m) (A : Fin n → Bool)
    (w : Fin n) : List (Fin m) → Option (Fin m)
  | [] => none
  | e :: rest => if G.crosses A e && isIncident G w e then some e else steinerCrossEdgeAux G A w rest

/-- Unique edge crossing `A` incident to Steiner vertex `w ∈ A \ S` (or `none` if Class II). -/
def steinerCrossEdge {n m : Nat} (G : Multigraph n m) (A : Fin n → Bool) (w : Fin n) : Option (Fin m) :=
  steinerCrossEdgeAux G A w (List.finRange m)

private theorem steinerCrossEdgeAux_none_iff {n m : Nat} (G : Multigraph n m) (A : Fin n → Bool)
    (w : Fin n) :
    ∀ l : List (Fin m), steinerCrossEdgeAux G A w l = none ↔
      ∀ e ∈ l, (G.crosses A e && isIncident G w e) = false
  | [] => by simp [steinerCrossEdgeAux]
  | a :: rest => by
    unfold steinerCrossEdgeAux
    cases ha : (G.crosses A a && isIncident G w a)
    · simp only [Bool.false_eq_true, ↓reduceIte, steinerCrossEdgeAux_none_iff G A w rest]
      constructor
      · intro h e he
        cases he with
        | head => exact ha
        | tail _ hm => exact h e hm
      · intro h e he; exact h e (List.Mem.tail _ he)
    · simp only [↓reduceIte]
      constructor
      · intro h; cases h
      · intro h; have := h a (List.Mem.head _); rw [ha] at this; cases this

private theorem steinerCrossEdgeAux_some_iff {n m : Nat} (G : Multigraph n m) (A : Fin n → Bool)
    (w : Fin n) (huniq : ∀ e1 e2 : Fin m, (G.crosses A e1 && isIncident G w e1) = true →
      (G.crosses A e2 && isIncident G w e2) = true → e1 = e2) :
    ∀ (l : List (Fin m)) (e : Fin m), e ∈ l →
      (steinerCrossEdgeAux G A w l = some e ↔ (G.crosses A e && isIncident G w e) = true)
  | [], _, hm => absurd hm (by simp)
  | a :: rest, e, hm => by
    unfold steinerCrossEdgeAux
    cases ha : (G.crosses A a && isIncident G w a)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hm with
      | head =>
        constructor
        · intro hs
          exfalso
          have hsound : ∀ (l' : List (Fin m)) (e' : Fin m),
              steinerCrossEdgeAux G A w l' = some e' → (G.crosses A e' && isIncident G w e') = true := by
            intro l'
            induction l' with
            | nil => intro _ h; cases h
            | cons b tl ih =>
              intro e' he'
              unfold steinerCrossEdgeAux at he'
              cases hb : (G.crosses A b && isIncident G w b)
              · simp only [hb, Bool.false_eq_true, ↓reduceIte] at he'; exact ih e' he'
              · simp only [hb, ↓reduceIte] at he'; cases he'; exact hb
          have := hsound rest a hs; rw [ha] at this; cases this
        · intro htr; rw [ha] at htr; cases htr
      | tail _ hmr => exact steinerCrossEdgeAux_some_iff G A w huniq rest e hmr
    · simp only [↓reduceIte]
      constructor
      · intro h; cases h; exact ha
      · intro he; exact congrArg some (huniq a e ha he)

theorem steinerCrossEdge_none_iff {n m : Nat} (G : Multigraph n m) (A : Fin n → Bool) (w : Fin n) :
    steinerCrossEdge G A w = none ↔
      ∀ e : Fin m, (G.crosses A e && isIncident G w e) = false := by
  unfold steinerCrossEdge
  rw [steinerCrossEdgeAux_none_iff]
  exact ⟨fun h e => h e (mem_finRange e), fun h e _ => h e⟩

theorem steinerCrossEdge_some_sound {n m : Nat} (G : Multigraph n m) (A : Fin n → Bool)
    (w : Fin n) (eB : Fin m) (h : steinerCrossEdge G A w = some eB) :
    G.crosses A eB = true ∧ isIncident G w eB = true := by
  suffices ∀ (l : List (Fin m)), steinerCrossEdgeAux G A w l = some eB →
      G.crosses A eB = true ∧ isIncident G w eB = true from
    this (List.finRange m) h
  intro l
  induction l with
  | nil => intro hc; cases hc
  | cons b tl ih =>
    intro hc
    unfold steinerCrossEdgeAux at hc
    cases hb : (G.crosses A b && isIncident G w b)
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hc; exact ih hc
    · simp only [hb, ↓reduceIte] at hc
      cases hc
      exact Bool.and_eq_true_iff.mp hb

theorem steinerCrossEdge_some_of_unique {n m : Nat} (G : Multigraph n m) (A : Fin n → Bool)
    (w : Fin n) (eB : Fin m)
    (heB : G.crosses A eB = true ∧ isIncident G w eB = true)
    (honly : ∀ e : Fin m, G.crosses A e = true → isIncident G w e = true → e = eB) :
    steinerCrossEdge G A w = some eB := by
  unfold steinerCrossEdge
  have huniq : ∀ e1 e2 : Fin m, (G.crosses A e1 && isIncident G w e1) = true →
      (G.crosses A e2 && isIncident G w e2) = true → e1 = e2 := by
    intro e1 e2 h1 h2
    have ⟨h1a, h1b⟩ := Bool.and_eq_true_iff.mp h1
    have ⟨h2a, h2b⟩ := Bool.and_eq_true_iff.mp h2
    exact (honly e1 h1a h1b).trans (honly e2 h2a h2b).symm
  exact (steinerCrossEdgeAux_some_iff G A w huniq (List.finRange m) eB (mem_finRange eB)).mpr
    (by simp [heB.1, heB.2])

/-! ### Transparent Definitions for `extractRootAtom` and `extractChildAtom` -/

/-- Transparent incidence predicate for `extractRootAtom`. -/
def rootAtomInc {n m : Nat} (G : Multigraph n m) (S : Fin n → Bool)
    (h : Fin (activeAtomEdges G S (fun _ => true)).length)
    (x : Fin (vertsOf S).length) : Bool :=
  let v := (vertsOf S)[x.val]'x.isLt
  match (activeAtomEdges G S (fun _ => true))[h.val]'h.isLt with
  | .inl e => isIncident G v e
  | .inr w => adjLink G w v

/-- Transparent incidence predicate for `extractChildAtom`. -/
def childAtomInc {n m : Nat} (G : Multigraph n m) (S A : Fin n → Bool)
    (h : Fin (activeAtomEdges G S A).length)
    (x : Fin (vertsOf (setInter A S)).length) : Bool :=
  let v := (vertsOf (setInter A S))[x.val]'x.isLt
  match (activeAtomEdges G S A)[h.val]'h.isLt with
  | .inl e => isIncident G v e
  | .inr w => adjLink G w v

/-- Transparent edge-kind classifier for `extractChildAtom`. -/
def childAtomKind {n m k : Nat} (G : Multigraph n m) (S A : Fin n → Bool)
    (TB : Fin k → Subgraph (contractShore G A))
    (h : Fin (activeAtomEdges G S A).length) : AtomEdgeKind k :=
  match (activeAtomEdges G S A)[h.val]'h.isLt with
  | .inl _ => .h0_2
  | .inr w =>
    match steinerCrossEdge G A w with
    | none => .h0_3
    | some eB =>
      match bdryColor G A TB eB with
      | none => .i0_3
      | some i => .qEdge i

/-- Transparent 2-edge boundary count for color `i` at terminal `x ∈ A ∩ S`. -/
def childB2UsedAt {n m k : Nat} (G : Multigraph n m) (S A : Fin n → Bool)
    (TB : Fin k → Subgraph (contractShore G A))
    (i : Fin k) (x : Fin (vertsOf (setInter A S)).length) : Nat :=
  let v := (vertsOf (setInter A S))[x.val]'x.isLt
  (List.finRange m).countP (fun e => G.crosses A e && isIncident G v e && cutEdgesOfTree G A (TB i) e)

/-- Transparent unused 2-edge boundary count at terminal `x ∈ A ∩ S`. -/
def childB2FreeAt {n m k : Nat} (G : Multigraph n m) (S A : Fin n → Bool)
    (TB : Fin k → Subgraph (contractShore G A))
    (x : Fin (vertsOf (setInter A S)).length) : Nat :=
  let v := (vertsOf (setInter A S))[x.val]'x.isLt
  (List.finRange m).countP (fun e => G.crosses A e && isIncident G v e && (bdryColor G A TB e).isNone)

private theorem setCard_eq_three_of_triple {n' : Nat} (p : Fin n' → Bool)
    {a b c : Fin n'} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hiff : ∀ x : Fin n', p x = true ↔ x = a ∨ x = b ∨ x = c) :
    setCard p = 3 := by
  have hcongr : ∀ x : Fin n', p x = ((((x == a) || (x == b)) || (x == c)) && true) := by
    intro x
    cases hpx : p x
    · cases ha : (x == a) <;> cases hb : (x == b) <;> cases hc : (x == c)
      · rfl
      · have := (hiff x).mpr (Or.inr (Or.inr (beq_iff_eq.mp hc))); rw [hpx] at this; cases this
      · have := (hiff x).mpr (Or.inr (Or.inl (beq_iff_eq.mp hb))); rw [hpx] at this; cases this
      · have := (hiff x).mpr (Or.inr (Or.inl (beq_iff_eq.mp hb))); rw [hpx] at this; cases this
      · have := (hiff x).mpr (Or.inl (beq_iff_eq.mp ha)); rw [hpx] at this; cases this
      · have := (hiff x).mpr (Or.inl (beq_iff_eq.mp ha)); rw [hpx] at this; cases this
      · have := (hiff x).mpr (Or.inl (beq_iff_eq.mp ha)); rw [hpx] at this; cases this
      · have := (hiff x).mpr (Or.inl (beq_iff_eq.mp ha)); rw [hpx] at this; cases this
    · rcases (hiff x).mp hpx with rfl | rfl | rfl <;> simp
  unfold setCard
  rw [countP_congr (List.finRange n') (fun x _ => hcongr x)]
  rw [countP_finRange_triple_and hab hac hbc (fun _ => true)]
  rfl

private theorem findFin_ne_of_ne {n : Nat} {U : Fin n → Bool} {a b : Fin n}
    (ha : a ∈ vertsOf U) (hb : b ∈ vertsOf U) (hne : a ≠ b) :
    findFin (vertsOf U) a ha ≠ findFin (vertsOf U) b hb := by
  intro heq
  have hval := congrArg (fun j : Fin (vertsOf U).length => (vertsOf U)[j.val]'j.isLt) heq
  rw [getElem_findFin, getElem_findFin] at hval
  exact hne hval

private theorem beq_comm_fin {n : Nat} (a b : Fin n) : (a == b) = (b == a) := by
  cases h1 : (a == b) <;> cases h2 : (b == a)
  · rfl
  · rw [beq_iff_eq.mp h2, beq_self_eq_true] at h1; cases h1
  · rw [beq_iff_eq.mp h1, beq_self_eq_true] at h2; cases h2
  · rfl

private theorem vertsOf_getElem_congr {n : Nat} {U V : Fin n → Bool} (h : U = V)
    (i : Nat) (hU : i < (vertsOf U).length) (hV : i < (vertsOf V).length) :
    (vertsOf U)[i]'hU = (vertsOf V)[i]'hV := by
  subst h; rfl

private theorem any_finRange_cast {k1 k2 : Nat} (h : k1 = k2)
    (p : Fin k1 → Bool) (q : Fin k2 → Bool)
    (hpq : ∀ (i : Nat) (h1 : i < k1) (h2 : i < k2), p ⟨i, h1⟩ = q ⟨i, h2⟩) :
    (List.finRange k1).any p = (List.finRange k2).any q := by
  subst h
  have heq : p = q := funext fun x => hpq x.val x.isLt x.isLt
  rw [heq]

/-- Helper: exact `cutSize` equality for the lifted cut `U_Z` on a general shore `A`
    satisfying `hA_indep` and `hA_bdry` (covers BOTH `extractRootAtom` at `A = univ` and `extractChildAtom`!). -/
private theorem shore_cut_lift_eq {n m : Nat} (G : Multigraph n m) (S A : Fin n → Bool)
    (hloopless : ∀ e : Fin m, G.isLoop e = false)
    (hdeg3 : ∀ w : Fin n, S w = false → cutDeg G w = 3)
    (hdist : ∀ w : Fin n, S w = false →
      ∀ e1 e2 : Fin m, ∀ x y : Fin n,
        e1 ≠ e2 → G.isLink e1 w x → G.isLink e2 w y → x ≠ y)
    (hA_indep : ∀ e : Fin m, A (G.u e) = true → A (G.v e) = true →
      S (G.u e) = true ∨ S (G.v e) = true)
    (hA_bdry : ∀ w : Fin n, A w = true → S w = false →
      G.crossEdges (fun x => x == w) (setCompl A) ≤ 1)
    (Z : Fin (vertsOf (setInter A S)).length → Bool) :
    let S1 := setInter A S
    let Z' : Fin n → Bool := fun v =>
      if hv : v ∈ vertsOf S1 then Z (findFin (vertsOf S1) v hv) else false
    let U_Z : Fin n → Bool := fun v =>
      if S1 v then Z' v
      else if A v && !S v then
        decide (2 ≤ (List.finRange m).countP (fun e => isIncident G v e && Z' (otherEndpoint G v e)))
      else false
    G.cutSize U_Z =
      (List.finRange (activeAtomEdges G S A).length).countP (fun h =>
        match (activeAtomEdges G S A)[h.val]'h.isLt with
        | .inl e =>
            (List.finRange (vertsOf S1).length).any (fun x => isIncident G ((vertsOf S1)[x.val]'x.isLt) e && Z x) &&
            (List.finRange (vertsOf S1).length).any (fun y => isIncident G ((vertsOf S1)[y.val]'y.isLt) e && !Z y)
        | .inr w =>
            match steinerCrossEdge G A w with
            | none =>
                (List.finRange (vertsOf S1).length).any (fun x => adjLink G w ((vertsOf S1)[x.val]'x.isLt) && Z x) &&
                (List.finRange (vertsOf S1).length).any (fun y => adjLink G w ((vertsOf S1)[y.val]'y.isLt) && !Z y)
            | some _ =>
                (List.finRange (vertsOf S1).length).any (fun x => adjLink G w ((vertsOf S1)[x.val]'x.isLt) && Z x)) +
      listSum (List.finRange (vertsOf S1).length) (fun x =>
        if Z x then (List.finRange m).countP (fun e => G.crosses A e && isIncident G ((vertsOf S1)[x.val]'x.isLt) e) else 0) := by
  intro S1 Z' U_Z
  have hZ'_of_idx : ∀ x : Fin (vertsOf S1).length, Z' ((vertsOf S1)[x.val]'x.isLt) = Z x := by
    intro x
    have hm := getElem_mem_list (vertsOf S1) x.val x.isLt
    simp only [Z', hm, ↓reduceDIte, findFin_getElem_of_noDup (noDup_vertsOf S1)]
  have hZ'_not_S1 : ∀ v : Fin n, S1 v = false → Z' v = false := by
    intro v hv
    have hnm : v ∉ vertsOf S1 := fun hm => by rw [(mem_vertsOf_iff S1 v).mp hm] at hv; cases hv
    simp [Z', hnm]
  have hUZ_of_S1 : ∀ v : Fin n, S1 v = true → U_Z v = Z' v := by
    intro v hv; simp [U_Z, hv]
  have hUZ_of_notA : ∀ v : Fin n, A v = false → U_Z v = false := by
    intro v hv
    have hS1f : S1 v = false := by simp [S1, setInter, hv]
    simp [U_Z, hS1f, hv]
  -- Evaluate the `activeAtomEdges` countP by splitting `inl` and `inr`.
  let P_act : Sum (Fin m) (Fin n) → Bool := fun s =>
    match s with
    | .inl e =>
        (List.finRange (vertsOf S1).length).any (fun x => isIncident G ((vertsOf S1)[x.val]'x.isLt) e && Z x) &&
        (List.finRange (vertsOf S1).length).any (fun y => isIncident G ((vertsOf S1)[y.val]'y.isLt) e && !Z y)
    | .inr w =>
        match steinerCrossEdge G A w with
        | none =>
            (List.finRange (vertsOf S1).length).any (fun x => adjLink G w ((vertsOf S1)[x.val]'x.isLt) && Z x) &&
            (List.finRange (vertsOf S1).length).any (fun y => adjLink G w ((vertsOf S1)[y.val]'y.isLt) && !Z y)
        | some _ =>
            (List.finRange (vertsOf S1).length).any (fun x => adjLink G w ((vertsOf S1)[x.val]'x.isLt) && Z x)
  have hact_split : (List.finRange (activeAtomEdges G S A).length).countP (fun h =>
        P_act ((activeAtomEdges G S A)[h.val]'h.isLt)) =
      (List.finRange m).countP (fun e => (S1 (G.u e) && S1 (G.v e)) && G.crosses U_Z e) +
      listSum (List.finRange n) (fun w =>
        if A w && !S w then (List.finRange m).countP (fun e => isIncident G w e && G.crosses U_Z e) else 0) := by
    rw [countP_finRange_getElem P_act (activeAtomEdges G S A)]
    unfold activeAtomEdges
    rw [countP_append, countP_map, countP_map]
    -- Piece 1 (`inl` half): edges with both endpoints in `S1`.
    have hpiece1 : ((List.finRange m).filter (fun e => S1 (G.u e) && S1 (G.v e))).countP (fun e => P_act (.inl e)) =
        (List.finRange m).countP (fun e => (S1 (G.u e) && S1 (G.v e)) && G.crosses U_Z e) := by
      rw [countP_filter_and]
      apply countP_congr
      intro e _
      cases hS1e : (S1 (G.u e) && S1 (G.v e))
      · rfl
      · simp only [Bool.true_and]
        have ⟨hS1u, hS1v⟩ := Bool.and_eq_true_iff.mp hS1e
        have hmu : G.u e ∈ vertsOf S1 := (mem_vertsOf_iff S1 _).mpr hS1u
        have hmv : G.v e ∈ vertsOf S1 := (mem_vertsOf_iff S1 _).mpr hS1v
        have hcr_iff : P_act (.inl e) = true ↔ (Z' (G.u e) != Z' (G.v e)) = true := by
          dsimp only [P_act]
          simp only [Bool.and_eq_true, List.any_eq_true]
          constructor
          · intro ⟨⟨x, _, hix, hZx⟩, ⟨y, _, hiy, hZy⟩⟩
            have hux : (vertsOf S1)[x.val]'x.isLt = G.u e ∨ (vertsOf S1)[x.val]'x.isLt = G.v e := by
              unfold isIncident at hix
              cases Bool.or_eq_true_iff.mp hix with
              | inl h => exact Or.inl (beq_iff_eq.mp h).symm
              | inr h => exact Or.inr (beq_iff_eq.mp h).symm
            have huy : (vertsOf S1)[y.val]'y.isLt = G.u e ∨ (vertsOf S1)[y.val]'y.isLt = G.v e := by
              unfold isIncident at hiy
              cases Bool.or_eq_true_iff.mp hiy with
              | inl h => exact Or.inl (beq_iff_eq.mp h).symm
              | inr h => exact Or.inr (beq_iff_eq.mp h).symm
            have hZx' : Z' ((vertsOf S1)[x.val]'x.isLt) = true := by rw [hZ'_of_idx]; exact hZx
            have hZy' : Z' ((vertsOf S1)[y.val]'y.isLt) = false := by
              rw [hZ'_of_idx]; cases h1 : Z y <;> simp_all
            rcases hux with hx1 | hx2 <;> rcases huy with hy1 | hy2
            · rw [hx1] at hZx'; rw [hy1] at hZy'; rw [hZx'] at hZy'; cases hZy'
            · rw [hx1] at hZx'; rw [hy2] at hZy'; rw [hZx', hZy']; rfl
            · rw [hx2] at hZx'; rw [hy1] at hZy'; rw [hZx', hZy']; rfl
            · rw [hx2] at hZx'; rw [hy2] at hZy'; rw [hZx'] at hZy'; cases hZy'
          · intro hne
            let ix := findFin (vertsOf S1) (G.u e) hmu
            let iy := findFin (vertsOf S1) (G.v e) hmv
            have hix_inc : isIncident G ((vertsOf S1)[ix.val]'ix.isLt) e = true := by
              rw [getElem_findFin]; unfold isIncident; simp
            have hiy_inc : isIncident G ((vertsOf S1)[iy.val]'iy.isLt) e = true := by
              rw [getElem_findFin]; unfold isIncident; simp
            have hZu : Z ix = Z' (G.u e) := by rw [← hZ'_of_idx ix, getElem_findFin]
            have hZv : Z iy = Z' (G.v e) := by rw [← hZ'_of_idx iy, getElem_findFin]
            cases h1 : Z' (G.u e) <;> cases h2 : Z' (G.v e)
            · simp [h1, h2] at hne
            · exact ⟨⟨iy, mem_finRange iy, hiy_inc, by rw [hZv, h2]⟩,
                     ⟨ix, mem_finRange ix, hix_inc, by rw [hZu, h1]; rfl⟩⟩
            · exact ⟨⟨ix, mem_finRange ix, hix_inc, by rw [hZu, h1]⟩,
                     ⟨iy, mem_finRange iy, hiy_inc, by rw [hZv, h2]; rfl⟩⟩
            · simp [h1, h2] at hne
        have hcr_UZ : G.crosses U_Z e = (Z' (G.u e) != Z' (G.v e)) := by
          unfold Multigraph.crosses; rw [hUZ_of_S1 _ hS1u, hUZ_of_S1 _ hS1v]
        rw [hcr_UZ]
        cases h1 : P_act (.inl e) <;> cases h2 : (Z' (G.u e) != Z' (G.v e))
        · rfl
        · have := hcr_iff.mpr h2; rw [h1] at this; cases this
        · have := hcr_iff.mp h1; rw [h2] at this; cases this
        · rfl
    -- Piece 2 (`inr` half): Steiner vertices `w ∈ A \ S`.
    have hpiece2 : ((List.finRange n).filter (fun w => A w && !S w)).countP (fun w => P_act (.inr w)) =
        listSum (List.finRange n) (fun w =>
          if A w && !S w then (List.finRange m).countP (fun e => isIncident G w e && G.crosses U_Z e) else 0) := by
      rw [countP_filter_and, ← listSum_b2n]
      apply listSum_congr
      intro w _
      cases hAW : (A w && !S w)
      · simp [b2n]
      · simp only [Bool.true_and, ↓reduceIte]
        have ⟨hAw, hSw_b⟩ := Bool.and_eq_true_iff.mp hAW
        have hSw : S w = false := by cases h1 : S w <;> simp_all
        have hS1w : S1 w = false := by simp [S1, setInter, hSw]
        cases steiner_classify_bc G S A hloopless hdeg3 hdist hA_indep hA_bdry w hAw hSw with
        | inl hII =>
          have ⟨e1, e2, e3, x1, x2, x3, h12, h13, h23, hx12, hx13, hx23,
                hl1, hl2, hl3, hS1x1, hS1x2, hS1x3, hinc, hadj⟩ := hII
          have hAx1 : A x1 = true := (Bool.and_eq_true_iff.mp hS1x1).1
          have hAx2 : A x2 = true := (Bool.and_eq_true_iff.mp hS1x2).1
          have hAx3 : A x3 = true := (Bool.and_eq_true_iff.mp hS1x3).1
          have hnone : steinerCrossEdge G A w = none := by
            rw [steinerCrossEdge_none_iff]
            intro e
            cases hi : isIncident G w e
            · simp
            · rcases (hinc e).mp hi with rfl | rfl | rfl
              · rw [crosses_of_isLink hl1, hAw, hAx1]; rfl
              · rw [crosses_of_isLink hl2, hAw, hAx2]; rfl
              · rw [crosses_of_isLink hl3, hAw, hAx3]; rfl
          have hcnt_q : ∀ q : Fin m → Bool,
              (List.finRange m).countP (fun e => isIncident G w e && q e) =
                b2n (q e1) + b2n (q e2) + b2n (q e3) := by
            intro q
            rw [← countP_finRange_triple_and h12 h13 h23 q]
            apply countP_congr
            intro e _
            cases hi : isIncident G w e
            · have hf : (((e == e1) || (e == e2)) || (e == e3)) = false := by
                cases h1 : (e == e1) <;> cases h2 : (e == e2) <;> cases h3 : (e == e3)
                · rfl
                · have := (hinc e).mpr (Or.inr (Or.inr (beq_iff_eq.mp h3))); rw [hi] at this; cases this
                · have := (hinc e).mpr (Or.inr (Or.inl (beq_iff_eq.mp h2))); rw [hi] at this; cases this
                · have := (hinc e).mpr (Or.inr (Or.inl (beq_iff_eq.mp h2))); rw [hi] at this; cases this
                · have := (hinc e).mpr (Or.inl (beq_iff_eq.mp h1)); rw [hi] at this; cases this
                · have := (hinc e).mpr (Or.inl (beq_iff_eq.mp h1)); rw [hi] at this; cases this
                · have := (hinc e).mpr (Or.inl (beq_iff_eq.mp h1)); rw [hi] at this; cases this
                · have := (hinc e).mpr (Or.inl (beq_iff_eq.mp h1)); rw [hi] at this; cases this
              rw [hf]
            · rcases (hinc e).mp hi with rfl | rfl | rfl <;> simp
          have hdeg_Z : (List.finRange m).countP (fun e => isIncident G w e && Z' (otherEndpoint G w e)) =
              b2n (Z' x1) + b2n (Z' x2) + b2n (Z' x3) := by
            rw [hcnt_q (fun e => Z' (otherEndpoint G w e)),
                otherEndpoint_eq_of_isLink_bc (hloopless e1) hl1,
                otherEndpoint_eq_of_isLink_bc (hloopless e2) hl2,
                otherEndpoint_eq_of_isLink_bc (hloopless e3) hl3]
          have hUZw : U_Z w = decide (2 ≤ b2n (Z' x1) + b2n (Z' x2) + b2n (Z' x3)) := by
            simp [U_Z, hS1w, hAW, hdeg_Z]
          have hrhs : (List.finRange m).countP (fun e => isIncident G w e && G.crosses U_Z e) =
              b2n (U_Z w != Z' x1) + b2n (U_Z w != Z' x2) + b2n (U_Z w != Z' x3) := by
            rw [hcnt_q (G.crosses U_Z),
                crosses_of_isLink hl1, crosses_of_isLink hl2, crosses_of_isLink hl3,
                hUZ_of_S1 x1 hS1x1, hUZ_of_S1 x2 hS1x2, hUZ_of_S1 x3 hS1x3]
          have hmx1 : x1 ∈ vertsOf S1 := (mem_vertsOf_iff S1 x1).mpr hS1x1
          have hmx2 : x2 ∈ vertsOf S1 := (mem_vertsOf_iff S1 x2).mpr hS1x2
          have hmx3 : x3 ∈ vertsOf S1 := (mem_vertsOf_iff S1 x3).mpr hS1x3
          have hEx_t : (List.finRange (vertsOf S1).length).any
              (fun x => adjLink G w ((vertsOf S1)[x.val]'x.isLt) && Z x) =
              (Z' x1 || Z' x2 || Z' x3) := by
            cases h1 : (List.finRange (vertsOf S1).length).any
                (fun x => adjLink G w ((vertsOf S1)[x.val]'x.isLt) && Z x) <;>
            cases h2 : (Z' x1 || Z' x2 || Z' x3)
            · rfl
            · exfalso
              have htrue : ∃ x : Fin (vertsOf S1).length, adjLink G w ((vertsOf S1)[x.val]'x.isLt) = true ∧ Z x = true := by
                rcases Bool.or_eq_true_iff.mp h2 with h12' | h3'
                · rcases Bool.or_eq_true_iff.mp h12' with h1' | h2'
                  · refine ⟨findFin (vertsOf S1) x1 hmx1, ?_, ?_⟩
                    · rw [getElem_findFin]; exact (hadj x1).mpr (Or.inl rfl)
                    · rw [← hZ'_of_idx, getElem_findFin]; exact h1'
                  · refine ⟨findFin (vertsOf S1) x2 hmx2, ?_, ?_⟩
                    · rw [getElem_findFin]; exact (hadj x2).mpr (Or.inr (Or.inl rfl))
                    · rw [← hZ'_of_idx, getElem_findFin]; exact h2'
                · refine ⟨findFin (vertsOf S1) x3 hmx3, ?_, ?_⟩
                  · rw [getElem_findFin]; exact (hadj x3).mpr (Or.inr (Or.inr rfl))
                  · rw [← hZ'_of_idx, getElem_findFin]; exact h3'
              have ⟨x, hx1, hx2⟩ := htrue
              have ha : (List.finRange (vertsOf S1).length).any
                  (fun x => adjLink G w ((vertsOf S1)[x.val]'x.isLt) && Z x) = true :=
                List.any_eq_true.mpr ⟨x, mem_finRange x, Bool.and_eq_true_iff.mpr ⟨hx1, hx2⟩⟩
              rw [h1] at ha; cases ha
            · exfalso
              have ⟨x, _, hx⟩ := List.any_eq_true.mp h1
              have ⟨hadjx, hZx⟩ := Bool.and_eq_true_iff.mp hx
              have hZx' : Z' ((vertsOf S1)[x.val]'x.isLt) = true := by rw [hZ'_of_idx]; exact hZx
              rcases (hadj _).mp hadjx with heq | heq | heq <;> rw [heq] at hZx' <;> simp [hZx'] at h2
            · rfl
          have hEx_f : (List.finRange (vertsOf S1).length).any
              (fun y => adjLink G w ((vertsOf S1)[y.val]'y.isLt) && !Z y) =
              (!Z' x1 || !Z' x2 || !Z' x3) := by
            cases h1 : (List.finRange (vertsOf S1).length).any
                (fun y => adjLink G w ((vertsOf S1)[y.val]'y.isLt) && !Z y) <;>
            cases h2 : (!Z' x1 || !Z' x2 || !Z' x3)
            · rfl
            · exfalso
              have htrue : ∃ y : Fin (vertsOf S1).length, adjLink G w ((vertsOf S1)[y.val]'y.isLt) = true ∧ (!Z y) = true := by
                rcases Bool.or_eq_true_iff.mp h2 with h12' | h3'
                · rcases Bool.or_eq_true_iff.mp h12' with h1' | h2'
                  · refine ⟨findFin (vertsOf S1) x1 hmx1, ?_, ?_⟩
                    · rw [getElem_findFin]; exact (hadj x1).mpr (Or.inl rfl)
                    · rw [← hZ'_of_idx, getElem_findFin]; exact h1'
                  · refine ⟨findFin (vertsOf S1) x2 hmx2, ?_, ?_⟩
                    · rw [getElem_findFin]; exact (hadj x2).mpr (Or.inr (Or.inl rfl))
                    · rw [← hZ'_of_idx, getElem_findFin]; exact h2'
                · refine ⟨findFin (vertsOf S1) x3 hmx3, ?_, ?_⟩
                  · rw [getElem_findFin]; exact (hadj x3).mpr (Or.inr (Or.inr rfl))
                  · rw [← hZ'_of_idx, getElem_findFin]; exact h3'
              have ⟨y, hy1, hy2⟩ := htrue
              have ha : (List.finRange (vertsOf S1).length).any
                  (fun y => adjLink G w ((vertsOf S1)[y.val]'y.isLt) && !Z y) = true :=
                List.any_eq_true.mpr ⟨y, mem_finRange y, Bool.and_eq_true_iff.mpr ⟨hy1, hy2⟩⟩
              rw [h1] at ha; cases ha
            · exfalso
              have ⟨y, _, hy⟩ := List.any_eq_true.mp h1
              have ⟨hadjy, hZy⟩ := Bool.and_eq_true_iff.mp hy
              have hZy' : (!Z' ((vertsOf S1)[y.val]'y.isLt)) = true := by rw [hZ'_of_idx]; exact hZy
              rcases (hadj _).mp hadjy with heq | heq | heq <;> rw [heq] at hZy' <;> simp [hZy'] at h2
            · rfl
          dsimp only [P_act]
          rw [hnone, hEx_t, hEx_f, hrhs, hUZw]
          cases Z' x1 <;> cases Z' x2 <;> cases Z' x3 <;> rfl
        | inr hIII =>
          have ⟨e1, e2, eB, x1, x2, xB, h12, h1B, h2B, hx12, hx1B, hx2B,
                hl1, hl2, hlB, hS1x1, hS1x2, hAxB, hinc, hadj⟩ := hIII
          have hAx1 : A x1 = true := (Bool.and_eq_true_iff.mp hS1x1).1
          have hAx2 : A x2 = true := (Bool.and_eq_true_iff.mp hS1x2).1
          have hsome : steinerCrossEdge G A w = some eB := by
            apply steinerCrossEdge_some_of_unique G A w eB
            · exact ⟨by rw [crosses_of_isLink hlB, hAw, hAxB]; rfl, isIncident_of_isLink_bc hlB⟩
            · intro e hcr hi
              rcases (hinc e).mp hi with rfl | rfl | rfl
              · rw [crosses_of_isLink hl1, hAw, hAx1] at hcr; cases hcr
              · rw [crosses_of_isLink hl2, hAw, hAx2] at hcr; cases hcr
              · rfl
          have hcnt_q : ∀ q : Fin m → Bool,
              (List.finRange m).countP (fun e => isIncident G w e && q e) =
                b2n (q e1) + b2n (q e2) + b2n (q eB) := by
            intro q
            rw [← countP_finRange_triple_and h12 h1B h2B q]
            apply countP_congr
            intro e _
            cases hi : isIncident G w e
            · have hf : (((e == e1) || (e == e2)) || (e == eB)) = false := by
                cases h1 : (e == e1) <;> cases h2 : (e == e2) <;> cases h3 : (e == eB)
                · rfl
                · have := (hinc e).mpr (Or.inr (Or.inr (beq_iff_eq.mp h3))); rw [hi] at this; cases this
                · have := (hinc e).mpr (Or.inr (Or.inl (beq_iff_eq.mp h2))); rw [hi] at this; cases this
                · have := (hinc e).mpr (Or.inr (Or.inl (beq_iff_eq.mp h2))); rw [hi] at this; cases this
                · have := (hinc e).mpr (Or.inl (beq_iff_eq.mp h1)); rw [hi] at this; cases this
                · have := (hinc e).mpr (Or.inl (beq_iff_eq.mp h1)); rw [hi] at this; cases this
                · have := (hinc e).mpr (Or.inl (beq_iff_eq.mp h1)); rw [hi] at this; cases this
                · have := (hinc e).mpr (Or.inl (beq_iff_eq.mp h1)); rw [hi] at this; cases this
              rw [hf]
            · rcases (hinc e).mp hi with rfl | rfl | rfl <;> simp
          have hZ'xB : Z' xB = false := hZ'_not_S1 xB (by simp [S1, setInter, hAxB])
          have hUZxB : U_Z xB = false := hUZ_of_notA xB hAxB
          have hdeg_Z : (List.finRange m).countP (fun e => isIncident G w e && Z' (otherEndpoint G w e)) =
              b2n (Z' x1) + b2n (Z' x2) := by
            rw [hcnt_q (fun e => Z' (otherEndpoint G w e)),
                otherEndpoint_eq_of_isLink_bc (hloopless e1) hl1,
                otherEndpoint_eq_of_isLink_bc (hloopless e2) hl2,
                otherEndpoint_eq_of_isLink_bc (hloopless eB) hlB, hZ'xB]
            rfl
          have hUZw : U_Z w = decide (2 ≤ b2n (Z' x1) + b2n (Z' x2)) := by
            simp [U_Z, hS1w, hAW, hdeg_Z]
          have hrhs : (List.finRange m).countP (fun e => isIncident G w e && G.crosses U_Z e) =
              b2n (U_Z w != Z' x1) + b2n (U_Z w != Z' x2) + b2n (U_Z w != false) := by
            rw [hcnt_q (G.crosses U_Z),
                crosses_of_isLink hl1, crosses_of_isLink hl2, crosses_of_isLink hlB,
                hUZ_of_S1 x1 hS1x1, hUZ_of_S1 x2 hS1x2, hUZxB]
          have hmx1 : x1 ∈ vertsOf S1 := (mem_vertsOf_iff S1 x1).mpr hS1x1
          have hmx2 : x2 ∈ vertsOf S1 := (mem_vertsOf_iff S1 x2).mpr hS1x2
          have hEx_t : (List.finRange (vertsOf S1).length).any
              (fun x => adjLink G w ((vertsOf S1)[x.val]'x.isLt) && Z x) =
              (Z' x1 || Z' x2) := by
            cases h1 : (List.finRange (vertsOf S1).length).any
                (fun x => adjLink G w ((vertsOf S1)[x.val]'x.isLt) && Z x) <;>
            cases h2 : (Z' x1 || Z' x2)
            · rfl
            · exfalso
              have htrue : ∃ x : Fin (vertsOf S1).length, adjLink G w ((vertsOf S1)[x.val]'x.isLt) = true ∧ Z x = true := by
                rcases Bool.or_eq_true_iff.mp h2 with h1' | h2'
                · refine ⟨findFin (vertsOf S1) x1 hmx1, ?_, ?_⟩
                  · rw [getElem_findFin]; exact (hadj x1).mpr (Or.inl rfl)
                  · rw [← hZ'_of_idx, getElem_findFin]; exact h1'
                · refine ⟨findFin (vertsOf S1) x2 hmx2, ?_, ?_⟩
                  · rw [getElem_findFin]; exact (hadj x2).mpr (Or.inr (Or.inl rfl))
                  · rw [← hZ'_of_idx, getElem_findFin]; exact h2'
              have ⟨x, hx1, hx2⟩ := htrue
              have ha : (List.finRange (vertsOf S1).length).any
                  (fun x => adjLink G w ((vertsOf S1)[x.val]'x.isLt) && Z x) = true :=
                List.any_eq_true.mpr ⟨x, mem_finRange x, Bool.and_eq_true_iff.mpr ⟨hx1, hx2⟩⟩
              rw [h1] at ha; cases ha
            · exfalso
              have ⟨x, _, hx⟩ := List.any_eq_true.mp h1
              have ⟨hadjx, hZx⟩ := Bool.and_eq_true_iff.mp hx
              have hZx' : Z' ((vertsOf S1)[x.val]'x.isLt) = true := by rw [hZ'_of_idx]; exact hZx
              rcases (hadj _).mp hadjx with heq | heq | heq
              · rw [heq] at hZx'; simp [hZx'] at h2
              · rw [heq] at hZx'; simp [hZx'] at h2
              · rw [heq, hZ'xB] at hZx'; cases hZx'
            · rfl
          dsimp only [P_act]
          rw [hsome, hEx_t, hrhs, hUZw]
          cases Z' x1 <;> cases Z' x2 <;> rfl
    rw [hpiece1, hpiece2]
  -- Evaluate the boundary 2-edge sum via `listSum_swap`.
  have hpiece3 : listSum (List.finRange (vertsOf S1).length) (fun x =>
        if Z x then (List.finRange m).countP (fun e => G.crosses A e && isIncident G ((vertsOf S1)[x.val]'x.isLt) e) else 0) =
      (List.finRange m).countP (fun e =>
        G.crosses A e && !((A (G.u e) && !S (G.u e)) || (A (G.v e) && !S (G.v e))) && G.crosses U_Z e) := by
    have h1 : listSum (List.finRange (vertsOf S1).length) (fun x =>
          if Z x then (List.finRange m).countP (fun e => G.crosses A e && isIncident G ((vertsOf S1)[x.val]'x.isLt) e) else 0) =
        listSum (List.finRange n) (fun v =>
          if S1 v && Z' v then (List.finRange m).countP (fun e => G.crosses A e && isIncident G v e) else 0) := by
      have hm1 : listSum (List.finRange (vertsOf S1).length) (fun x =>
            if Z x then (List.finRange m).countP (fun e => G.crosses A e && isIncident G ((vertsOf S1)[x.val]'x.isLt) e) else 0) =
          listSum (vertsOf S1) (fun v =>
            if Z' v then (List.finRange m).countP (fun e => G.crosses A e && isIncident G v e) else 0) := by
        have hstep : ∀ l : List (Fin n),
            listSum (List.finRange l.length) (fun i =>
              if Z' (l[i.val]'i.isLt) then (List.finRange m).countP (fun e => G.crosses A e && isIncident G (l[i.val]'i.isLt) e) else 0) =
            listSum l (fun v =>
              if Z' v then (List.finRange m).countP (fun e => G.crosses A e && isIncident G v e) else 0) := by
          intro l
          induction l with
          | nil => rfl
          | cons a t ih =>
            change listSum (List.finRange (t.length + 1)) _ = _
            rw [List.finRange_succ]
            simp only [listSum, listSum_map]
            exact congrArg (_ + ·) ih
        rw [← hstep (vertsOf S1)]
        apply listSum_congr
        intro x _
        rw [hZ'_of_idx x]
      rw [hm1]
      unfold vertsOf
      have hfilt : ∀ (l : List (Fin n)),
          listSum (l.filter S1) (fun v => if Z' v then (List.finRange m).countP (fun e => G.crosses A e && isIncident G v e) else 0) =
          listSum l (fun v => if S1 v && Z' v then (List.finRange m).countP (fun e => G.crosses A e && isIncident G v e) else 0) := by
        intro l
        induction l with
        | nil => rfl
        | cons a t ih =>
          cases hSa : S1 a
          · simp [hSa, listSum, ih]
          · simp [hSa, listSum, ih]
      exact hfilt (List.finRange n)
    rw [h1]
    have h2 : listSum (List.finRange n) (fun v =>
          if S1 v && Z' v then (List.finRange m).countP (fun e => G.crosses A e && isIncident G v e) else 0) =
        listSum (List.finRange n) (fun v =>
          listSum (List.finRange m) (fun e => b2n (S1 v && Z' v && G.crosses A e && isIncident G v e))) := by
      apply listSum_congr
      intro v _
      cases (S1 v && Z' v)
      · simp [b2n, listSum_zero]
      · simp [listSum_b2n]
    rw [h2, listSum_swap, ← listSum_b2n]
    apply listSum_congr
    intro e _
    rw [listSum_b2n]
    cases hcrA : G.crosses A e
    · simp only [Bool.and_false, Bool.false_and]
      rw [countP_eq_zero_of_false _ (fun _ => rfl)]
      rfl
    · unfold Multigraph.crosses at hcrA
      cases hAu : A (G.u e) <;> cases hAv : A (G.v e)
      · simp [hAu, hAv] at hcrA
      · -- `u ∉ A`, `v ∈ A`
        have hpt : ∀ x : Fin n, (S1 x && Z' x && true && isIncident G x e) =
            ((x == G.v e) && (S1 (G.v e) && Z' (G.v e))) := by
          intro x
          cases hxv : (x == G.v e)
          · simp only [Bool.false_and]
            cases hxu : (x == G.u e)
            · unfold isIncident; rw [beq_comm_fin (G.u e) x, beq_comm_fin (G.v e) x, hxu, hxv]; simp
            · rw [beq_iff_eq.mp hxu]; simp [S1, setInter, hAu]
          · rw [beq_iff_eq.mp hxv]
            have hincv : isIncident G (G.v e) e = true := by unfold isIncident; simp
            simp [hincv]
        rw [countP_congr (List.finRange n) (fun x _ => hpt x), countP_finRange_beq_and]
        have hUZu : U_Z (G.u e) = false := hUZ_of_notA _ hAu
        cases hSv : S (G.v e)
        · simp [S1, setInter, hAv, hSv, b2n]
        · have hS1v : S1 (G.v e) = true := by simp [S1, setInter, hAv, hSv]
          have hUZv : U_Z (G.v e) = Z' (G.v e) := hUZ_of_S1 _ hS1v
          unfold Multigraph.crosses
          rw [hUZu, hUZv]
          simp [S1, setInter, hAv, hSv]
      · -- `u ∈ A`, `v ∉ A`
        have hpt : ∀ x : Fin n, (S1 x && Z' x && true && isIncident G x e) =
            ((x == G.u e) && (S1 (G.u e) && Z' (G.u e))) := by
          intro x
          cases hxu : (x == G.u e)
          · simp only [Bool.false_and]
            cases hxv : (x == G.v e)
            · unfold isIncident
              have h1 : (G.u e == x) = false := beq_eq_false_of_ne (fun h => by rw [h, beq_self_eq_true] at hxu; cases hxu)
              have h2 : (G.v e == x) = false := beq_eq_false_of_ne (fun h => by rw [h, beq_self_eq_true] at hxv; cases hxv)
              rw [h1, h2]; simp
            · rw [beq_iff_eq.mp hxv]; simp [S1, setInter, hAv]
          · rw [beq_iff_eq.mp hxu]
            have hincu : isIncident G (G.u e) e = true := by unfold isIncident; simp
            simp [hincu]
        rw [countP_congr (List.finRange n) (fun x _ => hpt x), countP_finRange_beq_and]
        have hUZv : U_Z (G.v e) = false := hUZ_of_notA _ hAv
        cases hSu : S (G.u e)
        · simp [S1, setInter, hAu, hSu, b2n]
        · have hS1u : S1 (G.u e) = true := by simp [S1, setInter, hAu, hSu]
          have hUZu : U_Z (G.u e) = Z' (G.u e) := hUZ_of_S1 _ hS1u
          unfold Multigraph.crosses
          rw [hUZu, hUZv]
          simp [S1, setInter, hAu, hSu]
      · simp [hAu, hAv] at hcrA
  -- Combine Pieces 1, 2, 3 and match pointwise with `G.cutSize U_Z`!
  rw [hact_split, hpiece3]
  have hpiece2_swap : listSum (List.finRange n) (fun w =>
        if A w && !S w then (List.finRange m).countP (fun e => isIncident G w e && G.crosses U_Z e) else 0) =
      listSum (List.finRange m) (fun e =>
        (List.finRange n).countP (fun w => (A w && !S w) && isIncident G w e && G.crosses U_Z e)) := by
    have h1 : listSum (List.finRange n) (fun w =>
          if A w && !S w then (List.finRange m).countP (fun e => isIncident G w e && G.crosses U_Z e) else 0) =
        listSum (List.finRange n) (fun w =>
          listSum (List.finRange m) (fun e => b2n ((A w && !S w) && isIncident G w e && G.crosses U_Z e))) := by
      apply listSum_congr
      intro w _
      cases (A w && !S w)
      · simp [b2n, listSum_zero]
      · simp [listSum_b2n]
    rw [h1, listSum_swap]
    apply listSum_congr
    intro e _
    rw [listSum_b2n]
  rw [hpiece2_swap]
  unfold Multigraph.cutSize
  rw [← listSum_b2n, ← listSum_b2n, ← listSum_b2n, ← listSum_add, ← listSum_add]
  apply listSum_congr
  intro e _
  -- Check pointwise for each edge `e : Fin m` across `(A u, S u, A v, S v)`:
  have hinner : (List.finRange n).countP (fun w => (A w && !S w) && isIncident G w e && G.crosses U_Z e) =
      b2n (((A (G.u e) && !S (G.u e)) || (A (G.v e) && !S (G.v e))) && G.crosses U_Z e) := by
    have hnotboth : ¬ ((A (G.u e) && !S (G.u e)) = true ∧ (A (G.v e) && !S (G.v e)) = true) := by
      intro ⟨h1, h2⟩
      have ⟨hAu, hSu⟩ := Bool.and_eq_true_iff.mp h1
      have ⟨hAv, hSv⟩ := Bool.and_eq_true_iff.mp h2
      cases hA_indep e hAu hAv with
      | inl hs => rw [hs] at hSu; cases hSu
      | inr hs => rw [hs] at hSv; cases hSv
    have hne_uv : G.u e ≠ G.v e := by
      intro heq; have hl := hloopless e; unfold Multigraph.isLoop at hl
      rw [heq, beq_self_eq_true] at hl; cases hl
    have hpt : ∀ w : Fin n, ((A w && !S w) && isIncident G w e && G.crosses U_Z e) =
        (((w == G.u e) || (w == G.v e)) && ((A w && !S w) && G.crosses U_Z e)) := by
      intro w
      unfold isIncident
      have hc1 : (G.u e == w) = (w == G.u e) := by
        cases h1 : (G.u e == w) <;> cases h2 : (w == G.u e)
        · rfl
        · rw [beq_iff_eq.mp h2, beq_self_eq_true] at h1; cases h1
        · rw [beq_iff_eq.mp h1, beq_self_eq_true] at h2; cases h2
        · rfl
      have hc2 : (G.v e == w) = (w == G.v e) := by
        cases h1 : (G.v e == w) <;> cases h2 : (w == G.v e)
        · rfl
        · rw [beq_iff_eq.mp h2, beq_self_eq_true] at h1; cases h1
        · rw [beq_iff_eq.mp h1, beq_self_eq_true] at h2; cases h2
        · rfl
      rw [hc1, hc2]
      cases (w == G.u e) <;> cases (w == G.v e) <;> cases (A w && !S w) <;> cases G.crosses U_Z e <;> rfl
    rw [countP_congr (List.finRange n) (fun w _ => hpt w), countP_finRange_pair_and hne_uv]
    cases hu : (A (G.u e) && !S (G.u e)) <;> cases hv : (A (G.v e) && !S (G.v e))
    · simp [b2n]
    · simp [b2n]
    · simp [b2n]
    · exact absurd ⟨hu, hv⟩ hnotboth
  rw [hinner]
  cases hAu : A (G.u e) <;> cases hAv : A (G.v e)
  · have hcf : G.crosses U_Z e = false := by
      unfold Multigraph.crosses; rw [hUZ_of_notA _ hAu, hUZ_of_notA _ hAv]; rfl
    simp [S1, setInter, hAu, hAv, hcf, b2n]
  · cases hSv : S (G.v e) <;>
    · have hcrA : G.crosses A e = true := by unfold Multigraph.crosses; rw [hAu, hAv]; rfl
      simp [S1, setInter, hAu, hAv, hSv, hcrA, b2n]
  · cases hSu : S (G.u e) <;>
    · have hcrA : G.crosses A e = true := by unfold Multigraph.crosses; rw [hAu, hAv]; rfl
      simp [S1, setInter, hAu, hAv, hSu, hcrA, b2n]
  · have hcrA : G.crosses A e = false := by unfold Multigraph.crosses; rw [hAu, hAv]; rfl
    cases hSu : S (G.u e) <;> cases hSv : S (G.v e)
    · exfalso
      cases hA_indep e hAu hAv with
      | inl hs => rw [hSu] at hs; cases hs
      | inr hs => rw [hSv] at hs; cases hs
    · simp [S1, setInter, hAu, hAv, hSu, hSv, hcrA, b2n]
    · simp [S1, setInter, hAu, hAv, hSu, hSv, hcrA, b2n]
    · simp [S1, setInter, hAu, hAv, hSu, hSv, hcrA, b2n]

/-- Transparent Case 1 (Root Atom) extraction. -/
def extractRootAtom {k L n m : Nat} (G : Multigraph n m) (S : Fin n → Bool)
    (hconn : TermEdgeConnAtLeast G S L) (hst : MinCEStructure k L G S)
    (hindep : ∀ e : Fin m, S (G.u e) = true ∨ S (G.v e) = true) :
    RootAtomInstance L (vertsOf S).length (activeAtomEdges G S (fun _ => true)).length where
  inc := rootAtomInc G S
  inc_card := fun h => by
    have hmem := getElem_mem_list (activeAtomEdges G S (fun _ => true)) h.val h.isLt
    cases hsum : (activeAtomEdges G S (fun _ => true))[h.val]'h.isLt with
    | inl e =>
      left
      rw [hsum] at hmem
      unfold activeAtomEdges at hmem
      have he_filt : e ∈ (List.finRange m).filter (fun e => setInter (fun _ => true) S (G.u e) && setInter (fun _ => true) S (G.v e)) := by
        cases List.mem_append.mp hmem with
        | inl h1 =>
          have ⟨e', he', heq⟩ := List.mem_map.mp h1
          cases heq; exact he'
        | inr h2 =>
          have ⟨_, _, heq⟩ := List.mem_map.mp h2; cases heq
      have hpred := (List.mem_filter.mp he_filt).2
      have ⟨hSu, hSv⟩ := Bool.and_eq_true_iff.mp hpred
      simp only [setInter, Bool.true_and] at hSu hSv
      have hmu : G.u e ∈ vertsOf S := (mem_vertsOf_iff S _).mpr hSu
      have hmv : G.v e ∈ vertsOf S := (mem_vertsOf_iff S _).mpr hSv
      have hne_uv : G.u e ≠ G.v e := ne_of_isLink_loopless_bc (hst.loopless e) (isLink_self G e)
      rw [setCard_eq_two_iff_bc]
      refine ⟨findFin (vertsOf S) (G.u e) hmu, findFin (vertsOf S) (G.v e) hmv,
        findFin_ne_of_ne hmu hmv hne_uv, ?_⟩
      intro x
      unfold rootAtomInc; rw [hsum]; dsimp only
      constructor
      · intro hi
        unfold isIncident at hi
        cases Bool.or_eq_true_iff.mp hi with
        | inl hu =>
          left
          exact getElem_inj_of_noDup (noDup_vertsOf S) (by rw [getElem_findFin]; exact (beq_iff_eq.mp hu).symm)
        | inr hv =>
          right
          exact getElem_inj_of_noDup (noDup_vertsOf S) (by rw [getElem_findFin]; exact (beq_iff_eq.mp hv).symm)
      · intro hor
        rcases hor with rfl | rfl
        · rw [getElem_findFin]; unfold isIncident; simp
        · rw [getElem_findFin]; unfold isIncident; simp
    | inr w =>
      right
      rw [hsum] at hmem
      unfold activeAtomEdges at hmem
      have hw_filt : w ∈ (List.finRange n).filter (fun w => true && !S w) := by
        cases List.mem_append.mp hmem with
        | inl h1 => have ⟨_, _, heq⟩ := List.mem_map.mp h1; cases heq
        | inr h2 =>
          have ⟨w', hw', heq⟩ := List.mem_map.mp h2
          cases heq; exact hw'
      have hSw_b := (List.mem_filter.mp hw_filt).2
      have hSw : S w = false := by cases h1 : S w <;> simp_all
      have ⟨e1, e2, e3, x1, x2, x3, _, _, _, hx12, hx13, hx23, hl1, hl2, hl3, _, hadj⟩ :=
        steiner_three_edges_bc G hst.loopless w (hst.deg3 w hSw) (hst.distNeighbors w hSw)
      have hS_nb : ∀ e x, G.isLink e w x → S x = true := by
        intro e x hl
        cases hl with
        | inl h0 =>
          cases hindep e with
          | inl hu => rw [h0.1, hSw] at hu; cases hu
          | inr hv => exact h0.2 ▸ hv
        | inr h0 =>
          cases hindep e with
          | inl hu => exact h0.1 ▸ hu
          | inr hv => rw [h0.2, hSw] at hv; cases hv
      have hm1 : x1 ∈ vertsOf S := (mem_vertsOf_iff S x1).mpr (hS_nb e1 x1 hl1)
      have hm2 : x2 ∈ vertsOf S := (mem_vertsOf_iff S x2).mpr (hS_nb e2 x2 hl2)
      have hm3 : x3 ∈ vertsOf S := (mem_vertsOf_iff S x3).mpr (hS_nb e3 x3 hl3)
      apply setCard_eq_three_of_triple _
        (findFin_ne_of_ne hm1 hm2 hx12) (findFin_ne_of_ne hm1 hm3 hx13) (findFin_ne_of_ne hm2 hm3 hx23)
      intro x
      unfold rootAtomInc; rw [hsum]; dsimp only
      rw [hadj]
      constructor
      · intro hor
        rcases hor with h1 | h2 | h3
        · left; exact getElem_inj_of_noDup (noDup_vertsOf S) (by rw [getElem_findFin]; exact h1)
        · right; left; exact getElem_inj_of_noDup (noDup_vertsOf S) (by rw [getElem_findFin]; exact h2)
        · right; right; exact getElem_inj_of_noDup (noDup_vertsOf S) (by rw [getElem_findFin]; exact h3)
      · intro hor
        rcases hor with rfl | rfl | rfl
        · left; exact getElem_findFin _ _ _
        · right; left; exact getElem_findFin _ _ _
        · right; right; exact getElem_findFin _ _ _
  cut_ge := fun Z hZ hZc => by
    -- Reuse `shore_cut_lift_eq` at `A = fun _ => true` via zero-cast `vertsOf_getElem_congr`.
    let S1 : Fin n → Bool := setInter (fun _ : Fin n => true) S
    have hS1_eq : S1 = S := funext fun v => by simp [S1, setInter]
    have hlen : (vertsOf S1).length = (vertsOf S).length :=
      congrArg (fun U => (vertsOf U).length) hS1_eq
    let Z1 : Fin (vertsOf S1).length → Bool := fun x => Z ⟨x.val, Nat.lt_of_lt_of_eq x.isLt hlen⟩
    have hlift := shore_cut_lift_eq G S (fun _ => true) hst.loopless hst.deg3 hst.distNeighbors
      (fun e _ _ => hindep e)
      (fun w _ _ => by
        unfold Multigraph.crossEdges Multigraph.crossesBetween setCompl
        rw [countP_eq_zero_of_false _ (fun _ => by simp)]; omega)
      Z1
    have hnone_all : ∀ w : Fin n, steinerCrossEdge G (fun _ => true) w = none := by
      intro w; rw [steinerCrossEdge_none_iff]; intro e; unfold Multigraph.crosses; simp
    have hbdry_zero : listSum (List.finRange (vertsOf S1).length)
        (fun x => if Z1 x then
          (List.finRange m).countP (fun e => G.crosses (fun _ => true) e &&
            isIncident G ((vertsOf S1)[x.val]'x.isLt) e) else 0) = 0 := by
      have hz : listSum (List.finRange (vertsOf S1).length)
          (fun x => if Z1 x then
            (List.finRange m).countP (fun e => G.crosses (fun _ => true) e &&
              isIncident G ((vertsOf S1)[x.val]'x.isLt) e) else 0) =
          listSum (List.finRange (vertsOf S1).length) (fun _ => 0) := by
        apply listSum_congr
        intro x _
        cases Z1 x
        · rfl
        · simp only [↓reduceIte]
          rw [countP_eq_zero_of_false _ (fun e => by unfold Multigraph.crosses; simp)]
      rw [hz, listSum_zero]
    let Z' : Fin n → Bool := fun v =>
      if hv : v ∈ vertsOf S1 then Z1 (findFin (vertsOf S1) v hv) else false
    let U_Z : Fin n → Bool := fun v =>
      if S1 v then Z' v
      else if (true && !S v) then
        decide (2 ≤ (List.finRange m).countP (fun e => isIncident G v e && Z' (otherEndpoint G v e)))
      else false
    have hZ'_eq : ∀ x : Fin (vertsOf S).length, Z' ((vertsOf S)[x.val]'x.isLt) = Z x := by
      intro x
      let x1 : Fin (vertsOf S1).length := ⟨x.val, Nat.lt_of_lt_of_eq x.isLt hlen.symm⟩
      have hveq : (vertsOf S)[x.val]'x.isLt = (vertsOf S1)[x1.val]'x1.isLt :=
        (vertsOf_getElem_congr hS1_eq x.val x1.isLt x.isLt).symm
      rw [hveq]
      have hm := getElem_mem_list (vertsOf S1) x1.val x1.isLt
      have hff : findFin (vertsOf S1) ((vertsOf S1)[x1.val]'x1.isLt) hm = x1 :=
        findFin_getElem_of_noDup (noDup_vertsOf S1) x1 hm
      simp only [Z', hm, ↓reduceDIte, hff, Z1, x1]
    have hUZ_term : IsTerminalCut S U_Z := by
      have ⟨x1, hx1⟩ := hZ
      have ⟨x2, hx2⟩ := hZc
      have hS1x1 : S ((vertsOf S)[x1.val]'x1.isLt) = true :=
        (mem_vertsOf_iff S _).mp (getElem_mem_list (vertsOf S) x1.val x1.isLt)
      have hS1x2 : S ((vertsOf S)[x2.val]'x2.isLt) = true :=
        (mem_vertsOf_iff S _).mp (getElem_mem_list (vertsOf S) x2.val x2.isLt)
      have hZ2f : Z x2 = false := by unfold setCompl at hx2; cases h1 : Z x2 <;> simp_all
      refine ⟨⟨(vertsOf S)[x1.val]'x1.isLt, hS1x1, ?_⟩, ⟨(vertsOf S)[x2.val]'x2.isLt, hS1x2, ?_⟩⟩
      · simp [U_Z, S1, setInter, hS1x1, hZ'_eq x1, hx1]
      · simp [U_Z, S1, setInter, hS1x2, hZ'_eq x2, hZ2f]
    have hge : L ≤ G.cutSize U_Z := hconn U_Z hUZ_term
    have hmatch : (List.finRange (activeAtomEdges G S (fun _ => true)).length).countP (fun h =>
          match (activeAtomEdges G S (fun _ => true))[h.val]'h.isLt with
          | .inl e =>
              (List.finRange (vertsOf S1).length).any (fun x => isIncident G ((vertsOf S1)[x.val]'x.isLt) e && Z1 x) &&
              (List.finRange (vertsOf S1).length).any (fun y => isIncident G ((vertsOf S1)[y.val]'y.isLt) e && !Z1 y)
          | .inr w =>
              match steinerCrossEdge G (fun _ => true) w with
              | none =>
                  (List.finRange (vertsOf S1).length).any (fun x => adjLink G w ((vertsOf S1)[x.val]'x.isLt) && Z1 x) &&
                  (List.finRange (vertsOf S1).length).any (fun y => adjLink G w ((vertsOf S1)[y.val]'y.isLt) && !Z1 y)
              | some _ =>
                  (List.finRange (vertsOf S1).length).any (fun x => adjLink G w ((vertsOf S1)[x.val]'x.isLt) && Z1 x)) =
        (List.finRange (activeAtomEdges G S (fun _ => true)).length).countP (fun h =>
          (List.finRange (vertsOf S).length).any (fun x => rootAtomInc G S h x && Z x) &&
          (List.finRange (vertsOf S).length).any (fun y => rootAtomInc G S h y && !Z y)) := by
      apply countP_congr
      intro h _
      unfold rootAtomInc
      cases hval : (activeAtomEdges G S (fun _ => true))[h.val]'h.isLt with
      | inl e =>
        dsimp only
        have ha1 := any_finRange_cast hlen
          (fun x => isIncident G ((vertsOf S1)[x.val]'x.isLt) e && Z1 x)
          (fun x => isIncident G ((vertsOf S)[x.val]'x.isLt) e && Z x)
          (fun i h1 h2 => by
            dsimp only [Z1]
            rw [vertsOf_getElem_congr hS1_eq i h1 h2])
        have ha2 := any_finRange_cast hlen
          (fun y => isIncident G ((vertsOf S1)[y.val]'y.isLt) e && !Z1 y)
          (fun y => isIncident G ((vertsOf S)[y.val]'y.isLt) e && !Z y)
          (fun i h1 h2 => by
            dsimp only [Z1]
            rw [vertsOf_getElem_congr hS1_eq i h1 h2])
        rw [ha1, ha2]
      | inr w =>
        dsimp only
        rw [hnone_all w]
        dsimp only
        have ha1 := any_finRange_cast hlen
          (fun x => adjLink G w ((vertsOf S1)[x.val]'x.isLt) && Z1 x)
          (fun x => adjLink G w ((vertsOf S)[x.val]'x.isLt) && Z x)
          (fun i h1 h2 => by
            dsimp only [Z1]
            rw [vertsOf_getElem_congr hS1_eq i h1 h2])
        have ha2 := any_finRange_cast hlen
          (fun y => adjLink G w ((vertsOf S1)[y.val]'y.isLt) && !Z1 y)
          (fun y => adjLink G w ((vertsOf S)[y.val]'y.isLt) && !Z y)
          (fun i h1 h2 => by
            dsimp only [Z1]
            rw [vertsOf_getElem_congr hS1_eq i h1 h2])
        rw [ha1, ha2]
    change G.cutSize U_Z = _ + _ at hlift
    rw [hbdry_zero, Nat.add_zero, hmatch] at hlift
    omega

/-! ### Master `δ_G(A)` Partition Lemma & Transparent `extractChildAtom` -/

private theorem countP_crossA_decomp {n m : Nat} (G : Multigraph n m) (S A : Fin n → Bool)
    (hloopless : ∀ e : Fin m, G.isLoop e = false)
    (hdeg3 : ∀ w : Fin n, S w = false → cutDeg G w = 3)
    (hdist : ∀ w : Fin n, S w = false →
      ∀ e1 e2 : Fin m, ∀ x y : Fin n,
        e1 ≠ e2 → G.isLink e1 w x → G.isLink e2 w y → x ≠ y)
    (hA_indep : ∀ e : Fin m, A (G.u e) = true → A (G.v e) = true →
      S (G.u e) = true ∨ S (G.v e) = true)
    (hA_bdry : ∀ w : Fin n, A w = true → S w = false →
      G.crossEdges (fun x => x == w) (setCompl A) ≤ 1)
    (P : Fin m → Bool) (hP : ∀ e : Fin m, P e = true → G.crosses A e = true) :
    (List.finRange m).countP P =
      listSum (List.finRange (vertsOf (setInter A S)).length) (fun x =>
        (List.finRange m).countP (fun e => P e && isIncident G ((vertsOf (setInter A S))[x.val]'x.isLt) e)) +
      (List.finRange (activeAtomEdges G S A).length).countP (fun h =>
        match (activeAtomEdges G S A)[h.val]'h.isLt with
        | .inl _ => false
        | .inr w =>
          match steinerCrossEdge G A w with
          | none => false
          | some eB => P eB) := by
  let S1 := setInter A S
  -- Step 1: Rewrite the first sum over `Fin (vertsOf S1).length` as a filtered sum over `Fin n`.
  have hterm1 : listSum (List.finRange (vertsOf S1).length) (fun x =>
        (List.finRange m).countP (fun e => P e && isIncident G ((vertsOf S1)[x.val]'x.isLt) e)) =
      listSum (List.finRange n) (fun v =>
        if S1 v then (List.finRange m).countP (fun e => P e && isIncident G v e) else 0) := by
    have hstep : ∀ l : List (Fin n),
        listSum (List.finRange l.length) (fun i =>
          (List.finRange m).countP (fun e => P e && isIncident G (l[i.val]'i.isLt) e)) =
        listSum l (fun v => (List.finRange m).countP (fun e => P e && isIncident G v e)) := by
      intro l
      induction l with
      | nil => rfl
      | cons a t ih =>
        change listSum (List.finRange (t.length + 1)) _ = _
        rw [List.finRange_succ]; simp only [listSum, listSum_map]; exact congrArg (_ + ·) ih
    rw [hstep (vertsOf S1)]
    unfold vertsOf
    have hfilt : ∀ l : List (Fin n),
        listSum (l.filter S1) (fun v => (List.finRange m).countP (fun e => P e && isIncident G v e)) =
        listSum l (fun v => if S1 v then (List.finRange m).countP (fun e => P e && isIncident G v e) else 0) := by
      intro l
      induction l with
      | nil => rfl
      | cons a t ih =>
        cases hSa : S1 a <;> simp [hSa, listSum, ih]
    exact hfilt (List.finRange n)
  -- Step 2: Rewrite the second term over `activeAtomEdges` as a filtered sum over `Fin n`.
  have hterm2 : (List.finRange (activeAtomEdges G S A).length).countP (fun h =>
        match (activeAtomEdges G S A)[h.val]'h.isLt with
        | .inl _ => false
        | .inr w => match steinerCrossEdge G A w with | none => false | some eB => P eB) =
      listSum (List.finRange n) (fun w =>
        if A w && !S w then (List.finRange m).countP (fun e => P e && isIncident G w e) else 0) := by
    let q : Sum (Fin m) (Fin n) → Bool := fun s =>
      match s with
      | .inl _ => false
      | .inr w => match steinerCrossEdge G A w with | none => false | some eB => P eB
    rw [countP_finRange_getElem q (activeAtomEdges G S A)]
    unfold activeAtomEdges
    rw [countP_append, countP_map, countP_map]
    have h0 : ((List.finRange m).filter (fun e => setInter A S (G.u e) && setInter A S (G.v e))).countP
        (fun e => q (.inl e)) = 0 := countP_eq_zero_of_false _ (fun _ => rfl) _
    rw [h0, Nat.zero_add, countP_filter_and, ← listSum_b2n]
    apply listSum_congr
    intro w _
    cases hAW : (A w && !S w)
    · simp [b2n]
    · simp only [Bool.true_and, ↓reduceIte]
      have ⟨hAw, hSw_b⟩ := Bool.and_eq_true_iff.mp hAW
      have hSw : S w = false := by cases h1 : S w <;> simp_all
      cases steiner_classify_bc G S A hloopless hdeg3 hdist hA_indep hA_bdry w hAw hSw with
      | inl hII =>
        have ⟨e1, e2, e3, x1, x2, x3, _, _, _, _, _, _, hl1, hl2, hl3, hS1x1, hS1x2, hS1x3, hinc, _⟩ := hII
        have hAx1 := (Bool.and_eq_true_iff.mp hS1x1).1
        have hAx2 := (Bool.and_eq_true_iff.mp hS1x2).1
        have hAx3 := (Bool.and_eq_true_iff.mp hS1x3).1
        have hnone : steinerCrossEdge G A w = none := by
          rw [steinerCrossEdge_none_iff]
          intro e
          cases hi : isIncident G w e
          · simp
          · rcases (hinc e).mp hi with rfl | rfl | rfl
            · rw [crosses_of_isLink hl1, hAw, hAx1]; rfl
            · rw [crosses_of_isLink hl2, hAw, hAx2]; rfl
            · rw [crosses_of_isLink hl3, hAw, hAx3]; rfl
        have hzero : (List.finRange m).countP (fun e => P e && isIncident G w e) = 0 := by
          apply countP_eq_zero_of_false
          intro e
          cases hPe : P e
          · rfl
          · cases hi : isIncident G w e
            · rfl
            · exfalso
              have hcr := hP e hPe
              have hf := (steinerCrossEdge_none_iff G A w).mp hnone e
              rw [hcr, hi] at hf; cases hf
        dsimp only [q]
        rw [hnone, hzero]; rfl
      | inr hIII =>
        have ⟨e1, e2, eB, x1, x2, xB, _, _, _, _, _, _, hl1, hl2, hlB, hS1x1, hS1x2, hAxB, hinc, _⟩ := hIII
        have hAx1 := (Bool.and_eq_true_iff.mp hS1x1).1
        have hAx2 := (Bool.and_eq_true_iff.mp hS1x2).1
        have honly : ∀ e : Fin m, G.crosses A e = true → isIncident G w e = true → e = eB := by
          intro e hcr hi
          rcases (hinc e).mp hi with rfl | rfl | rfl
          · rw [crosses_of_isLink hl1, hAw, hAx1] at hcr; cases hcr
          · rw [crosses_of_isLink hl2, hAw, hAx2] at hcr; cases hcr
          · rfl
        have hsome : steinerCrossEdge G A w = some eB :=
          steinerCrossEdge_some_of_unique G A w eB
            ⟨by rw [crosses_of_isLink hlB, hAw, hAxB]; rfl, isIncident_of_isLink_bc hlB⟩ honly
        have hcongr : (List.finRange m).countP (fun e => P e && isIncident G w e) =
            (List.finRange m).countP (fun e => (e == eB) && P e) := by
          apply countP_congr
          intro e _
          cases hPe : P e
          · simp
          · cases hi : isIncident G w e
            · cases heq : (e == eB)
              · rfl
              · rw [beq_iff_eq.mp heq, isIncident_of_isLink_bc hlB] at hi; cases hi
            · rw [honly e (hP e hPe) hi, beq_self_eq_true]
        dsimp only [q]
        rw [hsome, hcongr, countP_finRange_beq_and]
  -- Step 3: Add both sums over `Fin n`, swap with `Fin m`, and evaluate pointwise!
  rw [hterm1, hterm2, ← listSum_add]
  have hcombine : listSum (List.finRange n) (fun v =>
        (if S1 v then (List.finRange m).countP (fun e => P e && isIncident G v e) else 0) +
        (if A v && !S v then (List.finRange m).countP (fun e => P e && isIncident G v e) else 0)) =
      listSum (List.finRange n) (fun v =>
        listSum (List.finRange m) (fun e => b2n (A v && P e && isIncident G v e))) := by
    apply listSum_congr
    intro v _
    cases hAv : A v <;> cases hSv : S v
    · simp [S1, setInter, hAv, hSv, b2n, listSum_zero]
    · simp [S1, setInter, hAv, hSv, b2n, listSum_zero]
    · simp [S1, setInter, hAv, hSv, listSum_b2n]
    · simp [S1, setInter, hAv, hSv, listSum_b2n]
  rw [hcombine, listSum_swap, ← listSum_b2n]
  apply listSum_congr
  intro e _
  rw [listSum_b2n]
  cases hPe : P e
  · simp only [Bool.and_false, Bool.false_and]
    rw [countP_eq_zero_of_false _ (fun _ => rfl)]; rfl
  · have hcr := hP e hPe
    unfold Multigraph.crosses at hcr
    cases hAu : A (G.u e) <;> cases hAv : A (G.v e)
    · simp [hAu, hAv] at hcr
    · have hpt : ∀ v : Fin n, (A v && true && isIncident G v e) = (v == G.v e) := by
        intro v
        cases hvv : (v == G.v e)
        · cases hvu : (v == G.u e)
          · unfold isIncident
            have h1 : (G.u e == v) = false := beq_eq_false_of_ne (fun h => by rw [h, beq_self_eq_true] at hvu; cases hvu)
            have h2 : (G.v e == v) = false := beq_eq_false_of_ne (fun h => by rw [h, beq_self_eq_true] at hvv; cases hvv)
            rw [h1, h2]; simp
          · rw [beq_iff_eq.mp hvu, hAu]; rfl
        · rw [beq_iff_eq.mp hvv, hAv]; unfold isIncident; simp
      rw [countP_congr (List.finRange n) (fun v _ => hpt v), countP_finRange_beq]; rfl
    · have hpt : ∀ v : Fin n, (A v && true && isIncident G v e) = (v == G.u e) := by
        intro v
        cases hvu : (v == G.u e)
        · cases hvv : (v == G.v e)
          · unfold isIncident
            have h1 : (G.u e == v) = false := beq_eq_false_of_ne (fun h => by rw [h, beq_self_eq_true] at hvu; cases hvu)
            have h2 : (G.v e == v) = false := beq_eq_false_of_ne (fun h => by rw [h, beq_self_eq_true] at hvv; cases hvv)
            rw [h1, h2]; simp
          · rw [beq_iff_eq.mp hvv, hAv]; rfl
        · rw [beq_iff_eq.mp hvu, hAu]; unfold isIncident; simp
      rw [countP_congr (List.finRange n) (fun v _ => hpt v), countP_finRange_beq]; rfl
    · simp [hAu, hAv] at hcr

/-- Helper: at every terminal `x ∈ A ∩ S`, `childB2FreeAt x + ∑_i childB2UsedAt i x` equals
    the total number of edges crossing `A` incident to `x`. -/
theorem childB2_sum_eq {n m k : Nat} (G : Multigraph n m) (S A : Fin n → Bool)
    {TB : Fin k → Subgraph (contractShore G A)}
    (hTB_disj : ∀ i j, i ≠ j → ∀ idx, (TB i).edges idx = true → (TB j).edges idx = false)
    (x : Fin (vertsOf (setInter A S)).length) :
    childB2FreeAt G S A TB x + listSum (List.finRange k) (fun i => childB2UsedAt G S A TB i x) =
      (List.finRange m).countP (fun e => G.crosses A e && isIncident G ((vertsOf (setInter A S))[x.val]'x.isLt) e) := by
  let v := (vertsOf (setInter A S))[x.val]'x.isLt
  unfold childB2FreeAt childB2UsedAt
  dsimp only
  have h1 : listSum (List.finRange k) (fun i =>
        (List.finRange m).countP (fun e => G.crosses A e && isIncident G v e && cutEdgesOfTree G A (TB i) e)) =
      listSum (List.finRange m) (fun e =>
        (List.finRange k).countP (fun i => G.crosses A e && isIncident G v e && cutEdgesOfTree G A (TB i) e)) := by
    have ha : listSum (List.finRange k) (fun i =>
          (List.finRange m).countP (fun e => G.crosses A e && isIncident G v e && cutEdgesOfTree G A (TB i) e)) =
        listSum (List.finRange k) (fun i =>
          listSum (List.finRange m) (fun e => b2n (G.crosses A e && isIncident G v e && cutEdgesOfTree G A (TB i) e))) := by
      apply listSum_congr; intro i _; rw [listSum_b2n]
    rw [ha, listSum_swap]
    apply listSum_congr; intro e _; rw [listSum_b2n]
  rw [h1, ← listSum_b2n, ← listSum_b2n, ← listSum_add]
  apply listSum_congr
  intro e _
  cases hci : (G.crosses A e && isIncident G v e)
  · simp only [Bool.false_and, b2n, Bool.false_eq_true, ↓reduceIte]
    rw [countP_eq_zero_of_false _ (fun _ => rfl)]
  · simp only [Bool.true_and]
    cases hbc : bdryColor G A TB e with
    | none =>
      have hall := (bdryColor_eq_none_iff G A TB e).mp hbc
      rw [countP_eq_zero_of_false _ hall]
      rfl
    | some i0 =>
      have hpt : ∀ i : Fin k, cutEdgesOfTree G A (TB i) e = (i == i0) := by
        intro i
        cases hi : cutEdgesOfTree G A (TB i) e
        · exact (beq_eq_false_of_ne (fun heq => by
            subst heq
            have htr := (bdryColor_eq_some_iff G A hTB_disj e i).mp hbc
            rw [hi] at htr; cases htr)).symm
        · have heq := cutEdgesOfTree_uniq hTB_disj e i i0 hi
            ((bdryColor_eq_some_iff G A hTB_disj e i0).mp hbc)
          rw [heq, beq_self_eq_true]
      rw [countP_congr (List.finRange k) (fun i _ => hpt i), countP_finRange_beq]
      rfl

/-- Transparent Case 2 (Tight-Cut-Free Child Atom) extraction. -/
def extractChildAtom {k L n m : Nat} (G : Multigraph n m) (S A : Fin n → Bool)
    (hconn : TermEdgeConnAtLeast G S L) (hst : MinCEStructure k L G S)
    (hA : IsNontrivialTightCut G S L A)
    (hmin : ∀ X, IsNontrivialTightCut G S L X → setCard A ≤ setCard X)
    (TB : Fin k → Subgraph (contractShore G A))
    (hTB_tree : ∀ i : Fin k, IsSteinerTree (contractShore G A) (contractTerminals A S) (TB i))
    (hTB_disj : ∀ i j, i ≠ j → ∀ idx, (TB i).edges idx = true → (TB j).edges idx = false)
    (hTB_unused : TightUnusedAt (contractShore G A) (contractTerminals A S) L TB) :
    ChildAtomInstance k L (vertsOf (setInter A S)).length (activeAtomEdges G S A).length where
  inc := childAtomInc G S A
  kind := childAtomKind G S A TB
  b2UsedAt := childB2UsedAt G S A TB
  b2FreeAt := childB2FreeAt G S A TB
  inc_card := fun h => by
    have ⟨hA_indep, hA_bdry⟩ := minimal_shore_properties hconn hst hA hmin
    have hmem := getElem_mem_list (activeAtomEdges G S A) h.val h.isLt
    cases hsum : (activeAtomEdges G S A)[h.val]'h.isLt with
    | inl e =>
      unfold childAtomKind; rw [hsum]; dsimp only
      rw [hsum] at hmem
      unfold activeAtomEdges at hmem
      have he_filt : e ∈ (List.finRange m).filter (fun e => setInter A S (G.u e) && setInter A S (G.v e)) := by
        cases List.mem_append.mp hmem with
        | inl h1 => have ⟨e', he', heq⟩ := List.mem_map.mp h1; cases heq; exact he'
        | inr h2 => have ⟨_, _, heq⟩ := List.mem_map.mp h2; cases heq
      have ⟨hS1u, hS1v⟩ := Bool.and_eq_true_iff.mp (List.mem_filter.mp he_filt).2
      have hmu : G.u e ∈ vertsOf (setInter A S) := (mem_vertsOf_iff _ _).mpr hS1u
      have hmv : G.v e ∈ vertsOf (setInter A S) := (mem_vertsOf_iff _ _).mpr hS1v
      have hne_uv : G.u e ≠ G.v e := ne_of_isLink_loopless_bc (hst.loopless e) (isLink_self G e)
      rw [setCard_eq_two_iff_bc]
      refine ⟨findFin (vertsOf (setInter A S)) (G.u e) hmu,
        findFin (vertsOf (setInter A S)) (G.v e) hmv,
        findFin_ne_of_ne hmu hmv hne_uv, ?_⟩
      intro x
      unfold childAtomInc; rw [hsum]; dsimp only
      constructor
      · intro hi
        unfold isIncident at hi
        cases Bool.or_eq_true_iff.mp hi with
        | inl hu => left; exact getElem_inj_of_noDup (noDup_vertsOf _) (by rw [getElem_findFin]; exact (beq_iff_eq.mp hu).symm)
        | inr hv => right; exact getElem_inj_of_noDup (noDup_vertsOf _) (by rw [getElem_findFin]; exact (beq_iff_eq.mp hv).symm)
      · intro hor
        rcases hor with rfl | rfl
        · rw [getElem_findFin]; unfold isIncident; simp
        · rw [getElem_findFin]; unfold isIncident; simp
    | inr w =>
      rw [hsum] at hmem
      unfold activeAtomEdges at hmem
      have hw_filt : w ∈ (List.finRange n).filter (fun w => A w && !S w) := by
        cases List.mem_append.mp hmem with
        | inl h1 => have ⟨_, _, heq⟩ := List.mem_map.mp h1; cases heq
        | inr h2 => have ⟨w', hw', heq⟩ := List.mem_map.mp h2; cases heq; exact hw'
      have ⟨hAw, hSw_b⟩ := Bool.and_eq_true_iff.mp (List.mem_filter.mp hw_filt).2
      have hSw : S w = false := by cases h1 : S w <;> simp_all
      cases steiner_classify_bc G S A hst.loopless hst.deg3 hst.distNeighbors hA_indep hA_bdry w hAw hSw with
      | inl hII =>
        have ⟨e1, e2, e3, x1, x2, x3, _, _, _, hx12, hx13, hx23,
              hl1, hl2, hl3, hS1x1, hS1x2, hS1x3, hinc, hadj⟩ := hII
        have hAx1 := (Bool.and_eq_true_iff.mp hS1x1).1
        have hAx2 := (Bool.and_eq_true_iff.mp hS1x2).1
        have hAx3 := (Bool.and_eq_true_iff.mp hS1x3).1
        have hnone : steinerCrossEdge G A w = none := by
          rw [steinerCrossEdge_none_iff]
          intro e
          cases hi : isIncident G w e
          · simp
          · rcases (hinc e).mp hi with rfl | rfl | rfl
            · rw [crosses_of_isLink hl1, hAw, hAx1]; rfl
            · rw [crosses_of_isLink hl2, hAw, hAx2]; rfl
            · rw [crosses_of_isLink hl3, hAw, hAx3]; rfl
        unfold childAtomKind; rw [hsum]; dsimp only; rw [hnone]; dsimp only
        have hm1 : x1 ∈ vertsOf (setInter A S) := (mem_vertsOf_iff _ _).mpr hS1x1
        have hm2 : x2 ∈ vertsOf (setInter A S) := (mem_vertsOf_iff _ _).mpr hS1x2
        have hm3 : x3 ∈ vertsOf (setInter A S) := (mem_vertsOf_iff _ _).mpr hS1x3
        apply setCard_eq_three_of_triple _
          (findFin_ne_of_ne hm1 hm2 hx12) (findFin_ne_of_ne hm1 hm3 hx13) (findFin_ne_of_ne hm2 hm3 hx23)
        intro x
        unfold childAtomInc; rw [hsum]; dsimp only; rw [hadj]
        constructor
        · intro hor
          rcases hor with h1 | h2 | h3
          · left; exact getElem_inj_of_noDup (noDup_vertsOf _) (by rw [getElem_findFin]; exact h1)
          · right; left; exact getElem_inj_of_noDup (noDup_vertsOf _) (by rw [getElem_findFin]; exact h2)
          · right; right; exact getElem_inj_of_noDup (noDup_vertsOf _) (by rw [getElem_findFin]; exact h3)
        · intro hor
          rcases hor with rfl | rfl | rfl
          · left; exact getElem_findFin _ _ _
          · right; left; exact getElem_findFin _ _ _
          · right; right; exact getElem_findFin _ _ _
      | inr hIII =>
        have ⟨e1, e2, eB, x1, x2, xB, _, _, _, hx12, _, _,
              hl1, hl2, hlB, hS1x1, hS1x2, hAxB, hinc, hadj⟩ := hIII
        have hAx1 := (Bool.and_eq_true_iff.mp hS1x1).1
        have hAx2 := (Bool.and_eq_true_iff.mp hS1x2).1
        have hsome : steinerCrossEdge G A w = some eB :=
          steinerCrossEdge_some_of_unique G A w eB
            ⟨by rw [crosses_of_isLink hlB, hAw, hAxB]; rfl, isIncident_of_isLink_bc hlB⟩
            (fun e hcr hi => by
              rcases (hinc e).mp hi with rfl | rfl | rfl
              · rw [crosses_of_isLink hl1, hAw, hAx1] at hcr; cases hcr
              · rw [crosses_of_isLink hl2, hAw, hAx2] at hcr; cases hcr
              · rfl)
        have h2eq : setCard (childAtomInc G S A h) = 2 := by
          have hm1 : x1 ∈ vertsOf (setInter A S) := (mem_vertsOf_iff _ _).mpr hS1x1
          have hm2 : x2 ∈ vertsOf (setInter A S) := (mem_vertsOf_iff _ _).mpr hS1x2
          rw [setCard_eq_two_iff_bc]
          refine ⟨findFin (vertsOf (setInter A S)) x1 hm1,
            findFin (vertsOf (setInter A S)) x2 hm2,
            findFin_ne_of_ne hm1 hm2 hx12, ?_⟩
          intro x
          unfold childAtomInc; rw [hsum]; dsimp only; rw [hadj]
          constructor
          · intro hor
            rcases hor with h1 | h2 | h3
            · left; exact getElem_inj_of_noDup (noDup_vertsOf _) (by rw [getElem_findFin]; exact h1)
            · right; exact getElem_inj_of_noDup (noDup_vertsOf _) (by rw [getElem_findFin]; exact h2)
            · exfalso
              have hS1x := (mem_vertsOf_iff (setInter A S) _).mp (getElem_mem_list (vertsOf (setInter A S)) x.val x.isLt)
              rw [h3] at hS1x; simp [setInter, hAxB] at hS1x
          · intro hor
            rcases hor with rfl | rfl
            · left; exact getElem_findFin _ _ _
            · right; left; exact getElem_findFin _ _ _
        unfold childAtomKind; rw [hsum]; dsimp only; rw [hsome]; dsimp only
        cases bdryColor G A TB eB <;> exact h2eq
  deg_t0_eq := by
    have ⟨hA_indep, hA_bdry⟩ := minimal_shore_properties hconn hst hA hmin
    have hdec := countP_crossA_decomp G S A hst.loopless hst.deg3 hst.distNeighbors
      hA_indep hA_bdry (G.crosses A) (fun _ h => h)
    have h1 : listSum (List.finRange (vertsOf (setInter A S)).length) (fun x =>
          childB2FreeAt G S A TB x + listSum (List.finRange k) (fun i => childB2UsedAt G S A TB i x)) =
        listSum (List.finRange (vertsOf (setInter A S)).length) (fun x =>
          (List.finRange m).countP (fun e => G.crosses A e && isIncident G ((vertsOf (setInter A S))[x.val]'x.isLt) e)) :=
      listSum_congr _ (fun x _ => childB2_sum_eq G S A hTB_disj x)
    have h2 : (List.finRange (activeAtomEdges G S A).length).countP
          (fun h => match childAtomKind G S A TB h with | .i0_3 | .qEdge _ => true | _ => false) =
        (List.finRange (activeAtomEdges G S A).length).countP (fun h =>
          match (activeAtomEdges G S A)[h.val]'h.isLt with
          | .inl _ => false
          | .inr w => match steinerCrossEdge G A w with | none => false | some eB => G.crosses A eB) := by
      apply countP_congr
      intro h _
      unfold childAtomKind
      cases hval : (activeAtomEdges G S A)[h.val]'h.isLt with
      | inl _ => rfl
      | inr w =>
        dsimp only
        cases hce : steinerCrossEdge G A w with
        | none => rfl
        | some eB =>
          dsimp only
          have hcrB : G.crosses A eB = true := (steinerCrossEdge_some_sound G A w eB hce).1
          rw [hcrB]
          cases bdryColor G A TB eB <;> rfl
    rw [h1, h2, ← hdec]
    exact hA.2.2
  unused_t0_ge := by
    have ⟨hA_indep, hA_bdry⟩ := minimal_shore_properties hconn hst hA hmin
    let P : Fin m → Bool := fun e => G.crosses A e && (bdryColor G A TB e).isNone
    have hdec := countP_crossA_decomp G S A hst.loopless hst.deg3 hst.distNeighbors
      hA_indep hA_bdry P (fun _ h => (Bool.and_eq_true_iff.mp h).1)
    have h1 : listSum (List.finRange (vertsOf (setInter A S)).length) (childB2FreeAt G S A TB) =
        listSum (List.finRange (vertsOf (setInter A S)).length) (fun x =>
          (List.finRange m).countP (fun e => P e && isIncident G ((vertsOf (setInter A S))[x.val]'x.isLt) e)) := by
      apply listSum_congr
      intro x _
      unfold childB2FreeAt
      apply countP_congr
      intro e _
      dsimp only [P]
      cases G.crosses A e <;> cases isIncident G ((vertsOf (setInter A S))[x.val]'x.isLt) e <;>
        cases (bdryColor G A TB e).isNone <;> rfl
    have h2 : (List.finRange (activeAtomEdges G S A).length).countP
          (fun h => match childAtomKind G S A TB h with | .i0_3 => true | _ => false) =
        (List.finRange (activeAtomEdges G S A).length).countP (fun h =>
          match (activeAtomEdges G S A)[h.val]'h.isLt with
          | .inl _ => false
          | .inr w => match steinerCrossEdge G A w with | none => false | some eB => P eB) := by
      apply countP_congr
      intro h _
      unfold childAtomKind
      cases hval : (activeAtomEdges G S A)[h.val]'h.isLt with
      | inl _ => rfl
      | inr w =>
        dsimp only
        cases hce : steinerCrossEdge G A w with
        | none => rfl
        | some eB =>
          dsimp only
          have hcrB := (steinerCrossEdge_some_sound G A w eB hce).1
          dsimp only [P]; rw [hcrB, Bool.true_and]
          cases bdryColor G A TB eB <;> rfl
    rw [h1, h2, ← hdec]
    -- Show `k - 2 ≤ (List.finRange m).countP P` via `hTB_unused` at `contractVertex A`!
    have ⟨s, hs⟩ := (setCard_pos_iff (setInter A S)).mp (by have := hA.1; omega)
    have ⟨hAs, hSs⟩ := Bool.and_eq_true_iff.mp hs
    have hvA_SA : contractTerminals A S (contractVertex A) = true :=
      (contractTerminals_iff A S _).mpr ⟨s, contractProj_of_mem A hAs, hSs⟩
    have hvA_deg : cutDeg (contractShore G A) (contractVertex A) = L := by
      rw [contractShore_cutDeg_vertex G A, hA.2.2]
    have hbase := hTB_unused (contractVertex A) hvA_SA hvA_deg
    refine Nat.le_trans hbase ?_
    apply countP_le_of_inj_map (List.finRange (contractEdges G A).length) (List.finRange m) _ _
      (contractEdgeMap G A) (noDup_finRange _)
    · intro idx _ _; exact mem_finRange _
    · intro idx _ hidx
      have ⟨hcr, hnu⟩ := Bool.and_eq_true_iff.mp hidx
      have hGA_loop := contractShore_loopless A hst.loopless idx
      rw [crosses_singleton_of_loopless hGA_loop] at hcr
      have hcrA := (contractShore_incident_vertex_iff G A idx).mp hcr
      dsimp only [P]
      refine Bool.and_eq_true_iff.mpr ⟨hcrA, ?_⟩
      have hnone : bdryColor G A TB (contractEdgeMap G A idx) = none := by
        rw [bdryColor_eq_none_iff]
        intro i
        rw [cutEdgesOfTree_of_idx G A (TB i) idx hcrA]
        cases hti : (TB i).edges idx
        · rfl
        · exfalso
          have hany : (List.finRange k).any (fun c => (TB c).edges idx) = true :=
            List.any_eq_true.mpr ⟨i, mem_finRange i, hti⟩
          rw [hany] at hnu; cases hnu
      rw [hnone]; rfl
    · intro i1 _ i2 _ _ _ heq; exact contractEdgeMap_inj G A heq
  color_used_pos := fun i => by
    have ⟨hA_indep, hA_bdry⟩ := minimal_shore_properties hconn hst hA hmin
    let P : Fin m → Bool := cutEdgesOfTree G A (TB i)
    have hdec := countP_crossA_decomp G S A hst.loopless hst.deg3 hst.distNeighbors
      hA_indep hA_bdry P (fun _ h => (cutEdgesOfTree_iff G A (TB i) _).mp h |>.1)
    have h1 : listSum (List.finRange (vertsOf (setInter A S)).length) (fun x => childB2UsedAt G S A TB i x) =
        listSum (List.finRange (vertsOf (setInter A S)).length) (fun x =>
          (List.finRange m).countP (fun e => P e && isIncident G ((vertsOf (setInter A S))[x.val]'x.isLt) e)) := by
      apply listSum_congr
      intro x _
      unfold childB2UsedAt
      apply countP_congr
      intro e _
      dsimp only [P]
      cases hpe : cutEdgesOfTree G A (TB i) e
      · simp
      · have hcr := ((cutEdgesOfTree_iff G A (TB i) e).mp hpe).1
        simp [hcr]
    have h2 : (List.finRange (activeAtomEdges G S A).length).countP (fun h => childAtomKind G S A TB h == .qEdge i) =
        (List.finRange (activeAtomEdges G S A).length).countP (fun h =>
          match (activeAtomEdges G S A)[h.val]'h.isLt with
          | .inl _ => false
          | .inr w => match steinerCrossEdge G A w with | none => false | some eB => P eB) := by
      apply countP_congr
      intro h _
      unfold childAtomKind
      cases hval : (activeAtomEdges G S A)[h.val]'h.isLt with
      | inl _ => rfl
      | inr w =>
        dsimp only
        cases hce : steinerCrossEdge G A w with
        | none => rfl
        | some eB =>
          dsimp only
          cases hbc : bdryColor G A TB eB with
          | none =>
            dsimp only
            have hf := (bdryColor_eq_none_iff G A TB eB).mp hbc i
            dsimp only [P]; rw [hf]; rfl
          | some j =>
            dsimp only
            have htr := (bdryColor_eq_some_iff G A hTB_disj eB j).mp hbc
            dsimp only [P]
            by_cases hji : j = i
            · subst j; rw [htr]; simp
            · have hf : cutEdgesOfTree G A (TB i) eB = false := by
                cases hi : cutEdgesOfTree G A (TB i) eB
                · rfl
                · exact absurd (cutEdgesOfTree_uniq hTB_disj eB j i htr hi) hji
              rw [hf]
              cases hbeq : (AtomEdgeKind.qEdge j == AtomEdgeKind.qEdge i)
              · rfl
              · exfalso
                have heq := beq_iff_eq.mp hbeq
                cases heq
                exact hji rfl
    rw [h1, h2, ← hdec]
    -- Show `1 ≤ countP (cutEdgesOfTree G A (TB i))` via `Walk.firstHit` from a terminal `t ∈ Aᶜ ∩ S` to `vA`!
    have ⟨s, hs⟩ := (setCard_pos_iff (setInter A S)).mp (by have := hA.1; omega)
    have ⟨hAs, hSs⟩ := Bool.and_eq_true_iff.mp hs
    have ⟨t, ht⟩ := (setCard_pos_iff (setInter (setCompl A) S)).mp (by have := hA.2.1; omega)
    have ⟨hAtc, hSt⟩ := Bool.and_eq_true_iff.mp ht
    have hAt : A t = false := by unfold setCompl at hAtc; cases h1 : A t <;> simp_all
    have hvA_SA : contractTerminals A S (contractVertex A) = true :=
      (contractTerminals_iff A S _).mpr ⟨s, contractProj_of_mem A hAs, hSs⟩
    have ht_SA : contractTerminals A S (contractProj A t) = true :=
      (contractTerminals_iff A S _).mpr ⟨t, rfl, hSt⟩
    have ⟨w⟩ := (hTB_tree i).1.2 (contractProj A t) (contractVertex A)
      ((hTB_tree i).2.2 _ ht_SA) ((hTB_tree i).2.2 _ hvA_SA)
    have hne_tv : (contractProj A t == contractVertex A) = false :=
      beq_eq_false_of_ne (contractProj_ne_of_not_mem A hAt)
    have ⟨_, _, idx, hidx_T, hlink, _, _, _, hcr_vA, _, _, _⟩ :=
      w.firstHit (fun x => x == contractVertex A) hne_tv (beq_self_eq_true _)
    have hGA_loop := contractShore_loopless A hst.loopless idx
    rw [crosses_singleton_of_loopless hGA_loop] at hcr_vA
    have hcrA := (contractShore_incident_vertex_iff G A idx).mp hcr_vA
    have hpos : 0 < (List.finRange m).countP P :=
      (countP_pos_iff P (List.finRange m)).mpr
        ⟨contractEdgeMap G A idx, mem_finRange _,
          by dsimp only [P]; rw [cutEdgesOfTree_of_idx G A (TB i) idx hcrA]; exact hidx_T⟩
    omega
  cut_ge := fun Z hZ => by
    have ⟨hA_indep, hA_bdry⟩ := minimal_shore_properties hconn hst hA hmin
    have hlift := shore_cut_lift_eq G S A hst.loopless hst.deg3 hst.distNeighbors hA_indep hA_bdry Z
    let S1 := setInter A S
    let Z' : Fin n → Bool := fun v =>
      if hv : v ∈ vertsOf S1 then Z (findFin (vertsOf S1) v hv) else false
    let U_Z : Fin n → Bool := fun v =>
      if S1 v then Z' v
      else if A v && !S v then
        decide (2 ≤ (List.finRange m).countP (fun e => isIncident G v e && Z' (otherEndpoint G v e)))
      else false
    have hUZ_term : IsTerminalCut S U_Z := by
      have ⟨x1, hx1⟩ := hZ
      have hm1 := getElem_mem_list (vertsOf S1) x1.val x1.isLt
      have hS1x1 := (mem_vertsOf_iff S1 _).mp hm1
      have ⟨_, hSx1⟩ := Bool.and_eq_true_iff.mp hS1x1
      have ⟨t, ht⟩ := (setCard_pos_iff (setInter (setCompl A) S)).mp (by have := hA.2.1; omega)
      have ⟨hAtc, hSt⟩ := Bool.and_eq_true_iff.mp ht
      have hAt : A t = false := by unfold setCompl at hAtc; cases h1 : A t <;> simp_all
      refine ⟨⟨(vertsOf S1)[x1.val]'x1.isLt, hSx1, ?_⟩, ⟨t, hSt, ?_⟩⟩
      · simp only [U_Z, hS1x1, ↓reduceIte, Z', hm1, ↓reduceDIte, findFin_getElem_of_noDup (noDup_vertsOf S1)]
        exact hx1
      · simp [U_Z, S1, setInter, hAt]
    have hge : L ≤ G.cutSize U_Z := hconn U_Z hUZ_term
    have heq_atom : atomCutSize (childAtomInc G S A) (childAtomKind G S A TB)
        (childB2UsedAt G S A TB) (childB2FreeAt G S A TB) Z = G.cutSize U_Z := by
      unfold atomCutSize
      rw [hlift]
      congr 1
      · apply countP_congr
        intro h _
        unfold atomEdgeCrosses childAtomKind childAtomInc
        cases (activeAtomEdges G S A)[h.val]'h.isLt with
        | inl e => rfl
        | inr w =>
          dsimp only
          cases steinerCrossEdge G A w with
          | none => rfl
          | some eB =>
            dsimp only
            cases bdryColor G A TB eB <;> rfl
      · apply listSum_congr
        intro x _
        cases Z x
        · rfl
        · simp only [↓reduceIte]; exact childB2_sum_eq G S A hTB_disj x
    rw [heq_atom]
    exact hge
  tight_cut_free := fun Z hZ2 hZle => by
    have ⟨hA_indep, hA_bdry⟩ := minimal_shore_properties hconn hst hA hmin
    have hlift := shore_cut_lift_eq G S A hst.loopless hst.deg3 hst.distNeighbors hA_indep hA_bdry Z
    let S1 := setInter A S
    let Z' : Fin n → Bool := fun v =>
      if hv : v ∈ vertsOf S1 then Z (findFin (vertsOf S1) v hv) else false
    let U_Z : Fin n → Bool := fun v =>
      if S1 v then Z' v
      else if A v && !S v then
        decide (2 ≤ (List.finRange m).countP (fun e => isIncident G v e && Z' (otherEndpoint G v e)))
      else false
    have hUZ_sub_A : ∀ v : Fin n, U_Z v = true → A v = true := by
      intro v hv
      cases hAv : A v
      · simp [U_Z, S1, setInter, hAv] at hv
      · rfl
    have hUZ_inter_S : setCard (setInter U_Z S) = setCard Z := by
      unfold setCard
      have hcongr : (List.finRange (vertsOf S1).length).countP Z =
          (List.finRange (vertsOf S1).length).countP (fun x => (setInter U_Z S) ((vertsOf S1)[x.val]'x.isLt)) := by
        apply countP_congr
        intro x _
        have hm := getElem_mem_list (vertsOf S1) x.val x.isLt
        have hS1x := (mem_vertsOf_iff S1 _).mp hm
        have ⟨_, hSx⟩ := Bool.and_eq_true_iff.mp hS1x
        simp only [setInter, U_Z, hS1x, ↓reduceIte, Z', hm, ↓reduceDIte,
          findFin_getElem_of_noDup (noDup_vertsOf S1), hSx, Bool.and_true]
      rw [hcongr, countP_finRange_getElem (setInter U_Z S) (vertsOf S1)]
      unfold vertsOf
      symm
      apply countP_filter_of_imp
      intro v hv
      cases hAv : A v
      · simp [setInter, U_Z, S1, hAv]
      · cases hSv : S v
        · simp [setInter, hSv]
        · simp [S1, setInter, hAv, hSv] at hv
    have hUZ_cS_ge2 : 2 ≤ setCard (setInter (setCompl U_Z) S) := by
      have hle : setCard (setInter (setCompl A) S) ≤ setCard (setInter (setCompl U_Z) S) := by
        apply setCard_le
        intro v hv
        have ⟨hAvc, hSv⟩ := Bool.and_eq_true_iff.mp hv
        have hAv : A v = false := by unfold setCompl at hAvc; cases h1 : A v <;> simp_all
        simp [setInter, setCompl, U_Z, S1, hAv, hSv]
      have := hA.2.1; omega
    have hUZ_term : IsTerminalCut S U_Z := by
      have ⟨s1, hs1⟩ := (setCard_pos_iff (setInter U_Z S)).mp (by omega)
      have ⟨s2, hs2⟩ := (setCard_pos_iff (setInter (setCompl U_Z) S)).mp (by omega)
      have ⟨hU1, hS1⟩ := Bool.and_eq_true_iff.mp hs1
      have ⟨hU2c, hS2⟩ := Bool.and_eq_true_iff.mp hs2
      exact ⟨⟨s1, hS1, hU1⟩, ⟨s2, hS2, by unfold setCompl at hU2c; cases h1 : U_Z s2 <;> simp_all⟩⟩
    have hgeL : L ≤ G.cutSize U_Z := hconn U_Z hUZ_term
    have hlt_A : setCard U_Z < setCard A := by
      have ⟨x0, hx0⟩ : ∃ x0 : Fin (vertsOf S1).length, Z x0 = false := by
        apply Classical.byContradiction
        intro hno
        have hall : ∀ x : Fin (vertsOf S1).length, Z x = true := fun x => by
          cases hx : Z x
          · exact absurd ⟨x, hx⟩ hno
          · rfl
        have hcard_eq : setCard Z = (vertsOf S1).length := by
          unfold setCard; rw [countP_eq_length_of_true Z hall, length_finRange]
        dsimp only [S1] at hcard_eq
        omega
      have hm0 := getElem_mem_list (vertsOf S1) x0.val x0.isLt
      have hS1x0 := (mem_vertsOf_iff S1 _).mp hm0
      have hAx0 := (Bool.and_eq_true_iff.mp hS1x0).1
      apply setCard_lt hUZ_sub_A
      refine ⟨(vertsOf S1)[x0.val]'x0.isLt, hAx0, ?_⟩
      simp only [U_Z, hS1x0, ↓reduceIte, Z', hm0, ↓reduceDIte,
        findFin_getElem_of_noDup (noDup_vertsOf S1), hx0]
    have hneL : G.cutSize U_Z ≠ L := by
      intro heq
      have hleA := hmin U_Z ⟨by omega, hUZ_cS_ge2, heq⟩
      omega
    have heq_atom : atomCutSize (childAtomInc G S A) (childAtomKind G S A TB)
        (childB2UsedAt G S A TB) (childB2FreeAt G S A TB) Z = G.cutSize U_Z := by
      unfold atomCutSize
      rw [hlift]
      congr 1
      · apply countP_congr
        intro h _
        unfold atomEdgeCrosses childAtomKind childAtomInc
        cases (activeAtomEdges G S A)[h.val]'h.isLt with
        | inl e => rfl
        | inr w =>
          dsimp only
          cases steinerCrossEdge G A w with
          | none => rfl
          | some eB =>
            dsimp only
            cases bdryColor G A TB eB <;> rfl
      · apply listSum_congr
        intro x _
        cases Z x
        · rfl
        · simp only [↓reduceIte]; exact childB2_sum_eq G S A hTB_disj x
    rw [heq_atom]
    omega

/-! ### Public Specification Lemmas for `AtomGluing` (Contract 3 Exports) -/

theorem extractRootAtom_inc_inl {k L n m : Nat} (G : Multigraph n m) (S : Fin n → Bool)
    (hconn : TermEdgeConnAtLeast G S L) (hst : MinCEStructure k L G S)
    (hindep : ∀ e : Fin m, S (G.u e) = true ∨ S (G.v e) = true)
    (h : Fin (activeAtomEdges G S (fun _ => true)).length)
    (e : Fin m) (he : (activeAtomEdges G S (fun _ => true))[h.val]'h.isLt = .inl e)
    (v : Fin (vertsOf S).length) :
    (extractRootAtom G S hconn hst hindep).inc h v = true ↔
      isIncident G ((vertsOf S)[v.val]'v.isLt) e = true := by
  simp [extractRootAtom, rootAtomInc, he]

theorem extractRootAtom_inc_inr {k L n m : Nat} (G : Multigraph n m) (S : Fin n → Bool)
    (hconn : TermEdgeConnAtLeast G S L) (hst : MinCEStructure k L G S)
    (hindep : ∀ e : Fin m, S (G.u e) = true ∨ S (G.v e) = true)
    (h : Fin (activeAtomEdges G S (fun _ => true)).length)
    (w : Fin n) (hw : (activeAtomEdges G S (fun _ => true))[h.val]'h.isLt = .inr w)
    (v : Fin (vertsOf S).length) :
    (extractRootAtom G S hconn hst hindep).inc h v = true ↔
      ∃ e : Fin m, G.isLink e w ((vertsOf S)[v.val]'v.isLt) := by
  unfold extractRootAtom rootAtomInc
  dsimp only
  rw [hw]
  exact adjLink_iff G w ((vertsOf S)[v.val]'v.isLt)

theorem extractChildAtom_inc_inl {k L n m : Nat} (G : Multigraph n m) (S A : Fin n → Bool)
    (hconn : TermEdgeConnAtLeast G S L) (hst : MinCEStructure k L G S)
    (hA : IsNontrivialTightCut G S L A)
    (hmin : ∀ X, IsNontrivialTightCut G S L X → setCard A ≤ setCard X)
    (TB : Fin k → Subgraph (contractShore G A))
    (hTB_tree : ∀ i : Fin k, IsSteinerTree (contractShore G A) (contractTerminals A S) (TB i))
    (hTB_disj : ∀ i j, i ≠ j → ∀ idx, (TB i).edges idx = true → (TB j).edges idx = false)
    (hTB_unused : TightUnusedAt (contractShore G A) (contractTerminals A S) L TB)
    (h : Fin (activeAtomEdges G S A).length)
    (e : Fin m) (he : (activeAtomEdges G S A)[h.val]'h.isLt = .inl e)
    (v : Fin (vertsOf (setInter A S)).length) :
    (extractChildAtom G S A hconn hst hA hmin TB hTB_tree hTB_disj hTB_unused).inc h v = true ↔
      isIncident G ((vertsOf (setInter A S))[v.val]'v.isLt) e = true := by
  simp [extractChildAtom, childAtomInc, he]

theorem extractChildAtom_inc_inr {k L n m : Nat} (G : Multigraph n m) (S A : Fin n → Bool)
    (hconn : TermEdgeConnAtLeast G S L) (hst : MinCEStructure k L G S)
    (hA : IsNontrivialTightCut G S L A)
    (hmin : ∀ X, IsNontrivialTightCut G S L X → setCard A ≤ setCard X)
    (TB : Fin k → Subgraph (contractShore G A))
    (hTB_tree : ∀ i : Fin k, IsSteinerTree (contractShore G A) (contractTerminals A S) (TB i))
    (hTB_disj : ∀ i j, i ≠ j → ∀ idx, (TB i).edges idx = true → (TB j).edges idx = false)
    (hTB_unused : TightUnusedAt (contractShore G A) (contractTerminals A S) L TB)
    (h : Fin (activeAtomEdges G S A).length)
    (w : Fin n) (hw : (activeAtomEdges G S A)[h.val]'h.isLt = .inr w)
    (v : Fin (vertsOf (setInter A S)).length) :
    (extractChildAtom G S A hconn hst hA hmin TB hTB_tree hTB_disj hTB_unused).inc h v = true ↔
      ∃ e : Fin m, G.isLink e w ((vertsOf (setInter A S))[v.val]'v.isLt) := by
  unfold extractChildAtom childAtomInc
  dsimp only
  rw [hw]
  exact adjLink_iff G w ((vertsOf (setInter A S))[v.val]'v.isLt)

theorem extractChildAtom_kind_inl {k L n m : Nat} (G : Multigraph n m) (S A : Fin n → Bool)
    (hconn : TermEdgeConnAtLeast G S L) (hst : MinCEStructure k L G S)
    (hA : IsNontrivialTightCut G S L A)
    (hmin : ∀ X, IsNontrivialTightCut G S L X → setCard A ≤ setCard X)
    (TB : Fin k → Subgraph (contractShore G A))
    (hTB_tree : ∀ i : Fin k, IsSteinerTree (contractShore G A) (contractTerminals A S) (TB i))
    (hTB_disj : ∀ i j, i ≠ j → ∀ idx, (TB i).edges idx = true → (TB j).edges idx = false)
    (hTB_unused : TightUnusedAt (contractShore G A) (contractTerminals A S) L TB)
    (h : Fin (activeAtomEdges G S A).length)
    (e : Fin m) (he : (activeAtomEdges G S A)[h.val]'h.isLt = .inl e) :
    (extractChildAtom G S A hconn hst hA hmin TB hTB_tree hTB_disj hTB_unused).kind h = .h0_2 := by
  simp [extractChildAtom, childAtomKind, he]

theorem extractChildAtom_kind_inr_qEdge {k L n m : Nat} (G : Multigraph n m) (S A : Fin n → Bool)
    (hconn : TermEdgeConnAtLeast G S L) (hst : MinCEStructure k L G S)
    (hA : IsNontrivialTightCut G S L A)
    (hmin : ∀ X, IsNontrivialTightCut G S L X → setCard A ≤ setCard X)
    (TB : Fin k → Subgraph (contractShore G A))
    (hTB_tree : ∀ i : Fin k, IsSteinerTree (contractShore G A) (contractTerminals A S) (TB i))
    (hTB_disj : ∀ i j, i ≠ j → ∀ idx, (TB i).edges idx = true → (TB j).edges idx = false)
    (hTB_unused : TightUnusedAt (contractShore G A) (contractTerminals A S) L TB)
    (h : Fin (activeAtomEdges G S A).length)
    (w : Fin n) (hw : (activeAtomEdges G S A)[h.val]'h.isLt = .inr w) (i : Fin k) :
    (extractChildAtom G S A hconn hst hA hmin TB hTB_tree hTB_disj hTB_unused).kind h = .qEdge i ↔
      ∃ e : Fin m, cutEdgesOfTree G A (TB i) e = true ∧ isIncident G w e = true := by
  unfold extractChildAtom childAtomKind
  dsimp only
  rw [hw]
  dsimp only
  constructor
  · intro hq
    cases hce : steinerCrossEdge G A w with
    | none => rw [hce] at hq; cases hq
    | some eB =>
      rw [hce] at hq
      dsimp only at hq
      cases hbc : bdryColor G A TB eB with
      | none => rw [hbc] at hq; cases hq
      | some j =>
        rw [hbc] at hq
        dsimp only at hq
        cases hq
        have ⟨_, hinc⟩ := steinerCrossEdge_some_sound G A w eB hce
        have hcut := (bdryColor_eq_some_iff G A hTB_disj eB i).mp hbc
        exact ⟨eB, hcut, hinc⟩
  · intro ⟨e, hcut, hinc⟩
    have hcr := ((cutEdgesOfTree_iff G A (TB i) e).mp hcut).1
    have ⟨hA_indep, hA_bdry⟩ := minimal_shore_properties hconn hst hA hmin
    have hmem := getElem_mem_list (activeAtomEdges G S A) h.val h.isLt
    rw [hw] at hmem
    unfold activeAtomEdges at hmem
    have hw_filt : w ∈ (List.finRange n).filter (fun w => A w && !S w) := by
      cases List.mem_append.mp hmem with
      | inl h1 => have ⟨_, _, heq⟩ := List.mem_map.mp h1; cases heq
      | inr h2 => have ⟨w', hw', heq⟩ := List.mem_map.mp h2; cases heq; exact hw'
    have ⟨hAw, hSw_b⟩ := Bool.and_eq_true_iff.mp (List.mem_filter.mp hw_filt).2
    have hSw : S w = false := by cases h1 : S w <;> simp_all
    have hsome : steinerCrossEdge G A w = some e := by
      cases steiner_classify_bc G S A hst.loopless hst.deg3 hst.distNeighbors hA_indep hA_bdry w hAw hSw with
      | inl hII =>
        exfalso
        have ⟨e1, e2, e3, x1, x2, x3, _, _, _, _, _, _, hl1, hl2, hl3, hS1x1, hS1x2, hS1x3, hinc_w, _⟩ := hII
        have hAx1 := (Bool.and_eq_true_iff.mp hS1x1).1
        have hAx2 := (Bool.and_eq_true_iff.mp hS1x2).1
        have hAx3 := (Bool.and_eq_true_iff.mp hS1x3).1
        rcases (hinc_w e).mp hinc with rfl | rfl | rfl
        · rw [crosses_of_isLink hl1, hAw, hAx1] at hcr; cases hcr
        · rw [crosses_of_isLink hl2, hAw, hAx2] at hcr; cases hcr
        · rw [crosses_of_isLink hl3, hAw, hAx3] at hcr; cases hcr
      | inr hIII =>
        have ⟨e1, e2, eB, x1, x2, xB, _, _, _, _, _, _, hl1, hl2, hlB, hS1x1, hS1x2, hAxB, hinc_w, _⟩ := hIII
        have hAx1 := (Bool.and_eq_true_iff.mp hS1x1).1
        have hAx2 := (Bool.and_eq_true_iff.mp hS1x2).1
        have honly : ∀ e' : Fin m, G.crosses A e' = true → isIncident G w e' = true → e' = eB := by
          intro e' hcr' hi'
          rcases (hinc_w e').mp hi' with rfl | rfl | rfl
          · rw [crosses_of_isLink hl1, hAw, hAx1] at hcr'; cases hcr'
          · rw [crosses_of_isLink hl2, hAw, hAx2] at hcr'; cases hcr'
          · rfl
        have he_eq : e = eB := honly e hcr hinc
        rw [he_eq]
        exact steinerCrossEdge_some_of_unique G A w eB
          ⟨by rw [crosses_of_isLink hlB, hAw, hAxB]; rfl, isIncident_of_isLink_bc hlB⟩ honly
    have hbc : bdryColor G A TB e = some i :=
      (bdryColor_eq_some_iff G A hTB_disj e i).mpr hcut
    simp only [hsome, hbc]

theorem extractChildAtom_b2UsedAt {k L n m : Nat} (G : Multigraph n m) (S A : Fin n → Bool)
    (hconn : TermEdgeConnAtLeast G S L) (hst : MinCEStructure k L G S)
    (hA : IsNontrivialTightCut G S L A)
    (hmin : ∀ X, IsNontrivialTightCut G S L X → setCard A ≤ setCard X)
    (TB : Fin k → Subgraph (contractShore G A))
    (hTB_tree : ∀ i : Fin k, IsSteinerTree (contractShore G A) (contractTerminals A S) (TB i))
    (hTB_disj : ∀ i j, i ≠ j → ∀ idx, (TB i).edges idx = true → (TB j).edges idx = false)
    (hTB_unused : TightUnusedAt (contractShore G A) (contractTerminals A S) L TB)
    (i : Fin k) (v : Fin (vertsOf (setInter A S)).length) :
    (extractChildAtom G S A hconn hst hA hmin TB hTB_tree hTB_disj hTB_unused).b2UsedAt i v =
      (List.finRange m).countP (fun e =>
        cutEdgesOfTree G A (TB i) e && isIncident G ((vertsOf (setInter A S))[v.val]'v.isLt) e) := by
  unfold extractChildAtom childB2UsedAt
  dsimp only
  apply countP_congr
  intro e _
  cases hcut : cutEdgesOfTree G A (TB i) e
  · simp
  · have hcr := ((cutEdgesOfTree_iff G A (TB i) e).mp hcut).1
    simp [hcr]

/-- In `extractChildAtom`, the hypergraph vertex degree of `v ∈ A ∩ S` equals its graph `cutDeg`. -/
theorem extractChildAtom_vertexDeg {k L n m : Nat} (G : Multigraph n m) (S A : Fin n → Bool)
    (hconn : TermEdgeConnAtLeast G S L) (hst : MinCEStructure k L G S)
    (hA : IsNontrivialTightCut G S L A)
    (hmin : ∀ X, IsNontrivialTightCut G S L X → setCard A ≤ setCard X)
    (TB : Fin k → Subgraph (contractShore G A))
    (hTB_tree : ∀ i : Fin k, IsSteinerTree (contractShore G A) (contractTerminals A S) (TB i))
    (hTB_disj : ∀ i j, i ≠ j → ∀ idx, (TB i).edges idx = true → (TB j).edges idx = false)
    (hTB_unused : TightUnusedAt (contractShore G A) (contractTerminals A S) L TB)
    (v : Fin (vertsOf (setInter A S)).length) :
    (extractChildAtom G S A hconn hst hA hmin TB hTB_tree hTB_disj hTB_unused).vertexDeg v =
      cutDeg G ((vertsOf (setInter A S))[v.val]'v.isLt) := by
  have ⟨hA_indep, hA_bdry⟩ := minimal_shore_properties hconn hst hA hmin
  let S1 := setInter A S
  let s := (vertsOf S1)[v.val]'v.isLt
  have hms : s ∈ vertsOf S1 := getElem_mem_list (vertsOf S1) v.val v.isLt
  have hS1s : S1 s = true := (mem_vertsOf_iff S1 s).mp hms
  let Z : Fin (vertsOf S1).length → Bool := fun y => y == v
  let Z' : Fin n → Bool := fun u =>
    if hu : u ∈ vertsOf S1 then Z (findFin (vertsOf S1) u hu) else false
  let U_Z : Fin n → Bool := fun u =>
    if S1 u then Z' u
    else if A u && !S u then
      decide (2 ≤ (List.finRange m).countP (fun e => isIncident G u e && Z' (otherEndpoint G u e)))
    else false
  have hlift := shore_cut_lift_eq G S A hst.loopless hst.deg3 hst.distNeighbors hA_indep hA_bdry Z
  unfold ChildAtomInstance.vertexDeg extractChildAtom atomCutSize
  dsimp only
  have heq_rhs : (List.finRange (activeAtomEdges G S A).length).countP
        (atomEdgeCrosses (childAtomInc G S A) (childAtomKind G S A TB) Z) +
      listSum (List.finRange (vertsOf S1).length) (fun x =>
        if Z x then childB2FreeAt G S A TB x + listSum (List.finRange k) (fun i => childB2UsedAt G S A TB i x) else 0) =
      G.cutSize U_Z := by
    rw [hlift]
    congr 1
    · apply countP_congr
      intro h _
      unfold atomEdgeCrosses childAtomKind childAtomInc
      cases (activeAtomEdges G S A)[h.val]'h.isLt with
      | inl e => rfl
      | inr w =>
        dsimp only
        cases steinerCrossEdge G A w with
        | none => rfl
        | some eB =>
          dsimp only
          cases bdryColor G A TB eB <;> rfl
    · apply listSum_congr
      intro x _
      cases Z x
      · rfl
      · simp only [↓reduceIte]; exact childB2_sum_eq G S A hTB_disj x
  change (List.finRange (activeAtomEdges G S A).length).countP
        (atomEdgeCrosses (childAtomInc G S A) (childAtomKind G S A TB) Z) +
      listSum (List.finRange (vertsOf S1).length) (fun x =>
        if Z x then childB2FreeAt G S A TB x + listSum (List.finRange k) (fun i => childB2UsedAt G S A TB i x) else 0) = _
  rw [heq_rhs]
  unfold cutDeg
  apply cutSize_congr
  intro u
  have hZ'_eq : ∀ z : Fin n, Z' z = (z == s) := by
    intro z
    dsimp only [Z', Z]
    by_cases hz : z ∈ vertsOf S1
    · simp only [hz, ↓reduceDIte]
      cases hzs : (z == s)
      · exact beq_eq_false_of_ne (fun h => by
          have hval := congrArg (fun j : Fin (vertsOf S1).length => (vertsOf S1)[j.val]'j.isLt) h
          rw [getElem_findFin] at hval; rw [hval, beq_self_eq_true] at hzs; cases hzs)
      · have heq : findFin (vertsOf S1) z hz = v :=
          getElem_inj_of_noDup (noDup_vertsOf S1) (by rw [getElem_findFin]; exact beq_iff_eq.mp hzs)
        rw [heq, beq_self_eq_true]
    · simp only [hz, ↓reduceDIte]
      exact (beq_eq_false_of_ne (fun (h : z = s) => hz (h ▸ hms))).symm
  dsimp only [U_Z]
  cases hS1u : S1 u
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hus : (u == s) = false := beq_eq_false_of_ne (fun h => by rw [h, hS1s] at hS1u; cases hS1u)
    rw [hus]
    cases hAW : (A u && !S u)
    · rfl
    · simp only [↓reduceIte]
      have ⟨_, hSu_b⟩ := Bool.and_eq_true_iff.mp hAW
      have hSu : S u = false := by cases h1 : S u <;> simp_all
      -- `u` has at most 1 edge to `s` (by `hst.distNeighbors`), so count ≤ 1 < 2.
      have hle1 : (List.finRange m).countP (fun e => isIncident G u e && Z' (otherEndpoint G u e)) ≤ 1 := by
        apply Classical.byContradiction
        intro hgt
        have hpos : 0 < (List.finRange m).countP (fun e => isIncident G u e && Z' (otherEndpoint G u e)) := by omega
        have ⟨e1, _, he1⟩ := (countP_pos_iff _ _).mp hpos
        have hrem := countP_remove_one (fun e => isIncident G u e && Z' (otherEndpoint G u e))
          (noDup_finRange m) (mem_finRange e1)
        rw [he1] at hrem
        unfold b2n at hrem; simp only [↓reduceIte] at hrem
        have hpos2 : 0 < (List.finRange m).countP (fun e => (e != e1) && (isIncident G u e && Z' (otherEndpoint G u e))) := by omega
        have ⟨e2, _, he2⟩ := (countP_pos_iff _ _).mp hpos2
        have ⟨hne_b, he2'⟩ := Bool.and_eq_true_iff.mp he2
        have hne : e1 ≠ e2 := fun heq => by subst heq; simp at hne_b
        have ⟨hi1, ht1⟩ := Bool.and_eq_true_iff.mp he1
        have ⟨hi2, ht2⟩ := Bool.and_eq_true_iff.mp he2'
        rw [hZ'_eq] at ht1 ht2
        have hl1 : G.isLink e1 u s := (beq_iff_eq.mp ht1) ▸ isLink_otherEndpoint hi1
        have hl2 : G.isLink e2 u s := (beq_iff_eq.mp ht2) ▸ isLink_otherEndpoint hi2
        exact hst.distNeighbors u hSu e1 e2 s s hne hl1 hl2 rfl
      have hnot2 : ¬ (2 ≤ (List.finRange m).countP (fun e => isIncident G u e && Z' (otherEndpoint G u e))) := by omega
      simp [hnot2]
  · simp only [↓reduceIte, hZ'_eq]; rfl

end Kriesell
