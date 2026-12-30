import Kriesell.Pilot

/-!
  Kriesell/Menger.lean
  Pure Lean 4 core (`Init` + `Kriesell.Pilot` only) proof of Menger's Edge-Connectivity Theorem
  for finite undirected multigraphs `KriesellPilot.Multigraph n m`, via unit-capacity
  Ford–Fulkerson and flow decomposition, plus the singleton-shore boundary path corollary.

  Zero `sorry`, zero custom axioms, zero `native_decide`, zero Mathlib imports.
-/

namespace KriesellPilot

/-- Every vertex visited by `w` strictly before its final vertex is `≠ t`.
Equivalently, `w` never visits `t` before its final step. -/
def Walk.avoidsTargetBeforeEnd {n m : Nat} {G : Multigraph n m} {H : Subgraph G} {t : Fin n} :
    ∀ {x : Fin n}, Walk H x t → Prop
  | _, .nil _ => True
  | x, .cons _ _ _ rest => x ≠ t ∧ rest.avoidsTargetBeforeEnd

/-- Transport the destination endpoint of a walk along an equality. -/
def Walk.castDst {n m : Nat} {G : Multigraph n m} {H : Subgraph G}
    {x y y' : Fin n} (h : y = y') (w : Walk H x y) : Walk H x y' :=
  h ▸ w

theorem Walk.castDst_edgeList {n m : Nat} {G : Multigraph n m} {H : Subgraph G}
    {x y y' : Fin n} (h : y = y') (w : Walk H x y) :
    (w.castDst h).edgeList = w.edgeList := by
  subst h
  rfl

end KriesellPilot

namespace Kriesell

open KriesellPilot

/-! ## 1. Public Subgraph & Endpoint Definitions -/

/-- The full subgraph of `G` containing all vertices and all edge IDs. -/
def fullSubgraph {n m : Nat} (G : Multigraph n m) : Subgraph G where
  verts := fun _ => true
  edges := fun _ => true
  u_mem := fun _ _ => rfl
  v_mem := fun _ _ => rfl

/-- The endpoint of edge `e` other than `t` (assuming `e` is incident to `t`). -/
def nonTargetEndpoint {n m : Nat} (G : Multigraph n m) (t : Fin n) (e : Fin m) : Fin n :=
  if G.u e == t then G.v e else G.u e

/-- The subgraph of `G` obtained by deleting vertex `t` and all edges incident to `t`. -/
def avoidVertSubgraph {n m : Nat} (G : Multigraph n m) (t : Fin n) : Subgraph G where
  verts := fun x => x != t
  edges := fun e => (G.u e != t) && (G.v e != t)
  u_mem := fun _ h => (Bool.and_eq_true _ _).mp h |>.1
  v_mem := fun _ h => (Bool.and_eq_true _ _).mp h |>.2

/-! ## 2. Elementary `List`, `listSum`, `NoDup`, and Finite Pigeonhole Utilities -/

private theorem fin_bne_eq_true {n : Nat} {a b : Fin n} : (a != b) = true ↔ a ≠ b := by
  unfold bne
  constructor
  · intro h heq
    have hbeq : (a == b) = true := beq_iff_eq.mpr heq
    rw [hbeq] at h
    cases h
  · intro hne
    cases h : (a == b)
    · rfl
    · exact False.elim (hne (beq_iff_eq.mp h))

private theorem mem_finRange_self : ∀ {n : Nat} (i : Fin n), i ∈ List.finRange n
  | 0, i => Fin.elim0 i
  | _ + 1, ⟨0, _⟩ => by
      rw [List.finRange_succ]
      exact List.Mem.head _
  | _ + 1, ⟨k + 1, hk⟩ => by
      rw [List.finRange_succ]
      apply List.Mem.tail
      exact List.mem_map.mpr ⟨⟨k, Nat.lt_of_succ_lt_succ hk⟩, mem_finRange_self _, rfl⟩

private theorem length_finRange_self : ∀ (n : Nat), (List.finRange n).length = n
  | 0 => rfl
  | n + 1 => by
      rw [List.finRange_succ, List.length_cons, List.length_map, length_finRange_self n]

private theorem any_eq_true_iff {α : Type u} (p : α → Bool) :
    ∀ (l : List α), l.any p = true ↔ ∃ a ∈ l, p a = true
  | [] => by simp
  | a :: l => by
      simp only [List.any_cons, Bool.or_eq_true]
      constructor
      · intro h
        rcases h with ha | hl
        · exact ⟨a, List.Mem.head _, ha⟩
        · rcases (any_eq_true_iff p l).mp hl with ⟨b, hb, hpb⟩
          exact ⟨b, List.Mem.tail _ hb, hpb⟩
      · rintro ⟨b, hb, hpb⟩
        cases hb with
        | head => exact Or.inl hpb
        | tail _ hmem => exact Or.inr ((any_eq_true_iff p l).mpr ⟨b, hmem, hpb⟩)

private theorem countP_le_length {α : Type u} (p : α → Bool) :
    ∀ (l : List α), l.countP p ≤ l.length
  | [] => Nat.le_refl 0
  | a :: l => by
      have ih := countP_le_length p l
      rw [countP_cons_b2n, List.length_cons]
      unfold b2n
      cases p a <;> simp <;> omega

private theorem countP_le_of_imp {α : Type u} (p q : α → Bool) :
    ∀ (l : List α), (∀ a ∈ l, q a = true → p a = true) → l.countP q ≤ l.countP p
  | [], _ => Nat.le_refl 0
  | a :: l, himp => by
      have ih := countP_le_of_imp p q l (fun x hx => himp x (List.Mem.tail _ hx))
      have ha := himp a (List.Mem.head _)
      rw [countP_cons_b2n, countP_cons_b2n]
      unfold b2n
      cases hq : q a
      · cases p a <;> simp <;> omega
      · have hp : p a = true := ha hq
        rw [hp]
        simp
        omega

private theorem countP_lt_of_imp_exists {α : Type u} (p q : α → Bool) :
    ∀ (l : List α),
      (∀ a ∈ l, q a = true → p a = true) →
      (∃ a ∈ l, p a = true ∧ q a = false) →
      l.countP q < l.countP p
  | [], _, ⟨_, hmem, _⟩ => by cases hmem
  | x :: l, himp, ⟨a, ha, hpa, hqa⟩ => by
      cases ha with
      | head =>
          have hle := countP_le_of_imp p q l (fun y hy => himp y (List.Mem.tail _ hy))
          rw [countP_cons_b2n, countP_cons_b2n, hpa, hqa]
          unfold b2n
          simp
          omega
      | tail _ hmem =>
          have hlt := countP_lt_of_imp_exists p q l
            (fun y hy => himp y (List.Mem.tail _ hy))
            ⟨a, hmem, hpa, hqa⟩
          have hx := himp x (List.Mem.head _)
          rw [countP_cons_b2n, countP_cons_b2n]
          unfold b2n
          cases hqx : q x
          · cases p x <;> simp <;> omega
          · have hpx : p x = true := hx hqx
            rw [hpx]
            simp
            omega

private theorem noDup_map_inj {α : Type u} {β : Type v} (f : α → β)
    (hinj : ∀ x y : α, f x = f y → x = y) :
    ∀ {l : List α}, NoDup l → NoDup (l.map f)
  | [], .nil => .nil
  | a :: l, .cons hnot hnd => by
      rw [List.map_cons]
      refine .cons ?_ (noDup_map_inj f hinj hnd)
      intro hmem
      rcases List.mem_map.mp hmem with ⟨b, hb, hfb⟩
      have hab : b = a := hinj b a hfb
      subst hab
      exact hnot hb

private theorem noDup_finRange : ∀ (n : Nat), NoDup (List.finRange n)
  | 0 => .nil
  | n + 1 => by
      rw [List.finRange_succ]
      refine .cons ?_ (noDup_map_inj Fin.succ ?_ (noDup_finRange n))
      · intro hmem
        rcases List.mem_map.mp hmem with ⟨i, _, hi⟩
        have hval := congrArg Fin.val hi
        simp at hval
      · intro x y hxy
        apply Fin.ext
        have hval := congrArg Fin.val hxy
        simp at hval
        exact hval

private theorem noDup_filter {α : Type u} (p : α → Bool) :
    ∀ {l : List α}, NoDup l → NoDup (l.filter p)
  | [], .nil => .nil
  | a :: l, .cons hnot hnd => by
      have ih := noDup_filter p hnd
      cases hp : p a
      · simp [hp, ih]
      · have hcons : (a :: l).filter p = a :: l.filter p := by simp [hp]
        rw [hcons]
        refine .cons ?_ ih
        intro hmem
        exact hnot (List.mem_filter.mp hmem).1

private theorem noDup_append_singleton {α : Type u} :
    ∀ {l : List α} {a : α}, NoDup l → a ∉ l → NoDup (l ++ [a])
  | [], _, .nil, _ => .cons (by simp) .nil
  | x :: l, a, .cons hnot hnd, ha => by
      rw [List.cons_append]
      refine .cons ?_ (noDup_append_singleton hnd (fun hm => ha (List.Mem.tail _ hm)))
      intro hmem
      rcases List.mem_append.mp hmem with hl | hlast
      · exact hnot hl
      · cases hlast with
        | head => exact ha (List.Mem.head _)
        | tail _ hm => cases hm

private theorem noDup_reverse {α : Type u} :
    ∀ {l : List α}, NoDup l → NoDup l.reverse
  | [], .nil => .nil
  | a :: l, .cons hnot hnd => by
      rw [List.reverse_cons]
      refine noDup_append_singleton (noDup_reverse hnd) ?_
      intro hmem
      exact hnot (List.mem_reverse.mp hmem)

private theorem filter_ne_eq_self {α : Type u} [DecidableEq α] (a : α) :
    ∀ {l : List α}, a ∉ l → l.filter (fun x => if x = a then false else true) = l
  | [], _ => rfl
  | x :: l, hnot => by
      have hxa : x ≠ a := fun heq => hnot (heq ▸ List.Mem.head _)
      have htl : a ∉ l := fun hm => hnot (List.Mem.tail _ hm)
      rw [List.filter_cons]
      simp only [hxa, ite_false, ite_true]
      exact congrArg (x :: ·) (filter_ne_eq_self a htl)

private theorem length_filter_ne_succ {α : Type u} [DecidableEq α] (a : α) :
    ∀ {l : List α}, NoDup l → a ∈ l →
      (l.filter (fun x => if x = a then false else true)).length + 1 = l.length
  | [], .nil, hmem => by cases hmem
  | x :: l, .cons hnot hnd, hmem => by
      cases hmem with
      | head =>
          rw [List.filter_cons]
          simp only [ite_true, Bool.false_eq_true, ite_false]
          rw [filter_ne_eq_self a hnot]
          rfl
      | tail _ htl =>
          have hxa : x ≠ a := fun heq => hnot (heq ▸ htl)
          have ih := length_filter_ne_succ a hnd htl
          rw [List.filter_cons]
          simp only [hxa, ite_false, ite_true, List.length_cons]
          omega

/-- Finite pigeonhole + surjectivity for duplicate-free lists. -/
private theorem noDup_subset_length_le_and_surj {α : Type u} [DecidableEq α] :
    ∀ {s l : List α}, NoDup s → NoDup l → (∀ x ∈ s, x ∈ l) →
      s.length ≤ l.length ∧ (s.length = l.length → ∀ a ∈ l, a ∈ s)
  | [], l, .nil, _, _ => by
      refine ⟨Nat.zero_le _, ?_⟩
      intro hlen a ha
      cases l with
      | nil => cases ha
      | cons _ _ => simp at hlen
  | b :: s, l, .cons hnot hnd_s, hnd_l, hsub => by
      let p : α → Bool := fun x => if x = b then false else true
      let l' : List α := l.filter p
      have hb_l : b ∈ l := hsub b (List.Mem.head _)
      have hlen' : l'.length + 1 = l.length := length_filter_ne_succ b hnd_l hb_l
      have hnd_l' : NoDup l' := noDup_filter p hnd_l
      have hsub' : ∀ x ∈ s, x ∈ l' := by
        intro x hx
        have hxl : x ∈ l := hsub x (List.Mem.tail _ hx)
        have hxb : x ≠ b := fun heq => hnot (heq ▸ hx)
        exact List.mem_filter.mpr ⟨hxl, by simp [p, hxb]⟩
      have ⟨ih_le, ih_surj⟩ := noDup_subset_length_le_and_surj hnd_s hnd_l' hsub'
      refine ⟨by simp; omega, ?_⟩
      intro hlen a ha
      by_cases hab : a = b
      · subst hab
        exact List.Mem.head _
      · have hal' : a ∈ l' := List.mem_filter.mpr ⟨ha, by simp [p, hab]⟩
        have hlen_eq : s.length = l'.length := by simp at hlen; omega
        exact List.Mem.tail _ (ih_surj hlen_eq a hal')

private def findInList {α : Type u} (p : α → Bool) :
    (l : List α) → (∃ a ∈ l, p a = true) → { a : α // p a = true }
  | [], h => False.elim (by rcases h with ⟨_, hm, _⟩; cases hm)
  | a :: l, h =>
      if hp : p a = true then ⟨a, hp⟩
      else
        findInList p l (by
          rcases h with ⟨b, hb, hpb⟩
          cases hb with
          | head => exact False.elim (hp hpb)
          | tail _ hmem => exact ⟨b, hmem, hpb⟩)

/-! ### Integer List Sums -/

private def listSum : List Int → Int
  | [] => 0
  | x :: xs => x + listSum xs

private theorem listSum_map_congr {α : Type u} (f g : α → Int) :
    ∀ (l : List α), (∀ a ∈ l, f a = g a) → listSum (l.map f) = listSum (l.map g)
  | [], _ => rfl
  | a :: l, h => by
      simp only [List.map_cons, listSum]
      rw [h a (List.Mem.head _), listSum_map_congr f g l (fun x hx => h x (List.Mem.tail _ hx))]

private theorem listSum_map_zero {α : Type u} :
    ∀ (l : List α), listSum (l.map (fun _ => (0 : Int))) = 0
  | [] => rfl
  | _ :: l => by
      simp only [List.map_cons, listSum, listSum_map_zero l]
      omega

private theorem listSum_map_add {α : Type u} (f g : α → Int) :
    ∀ (l : List α),
      listSum (l.map (fun a => f a + g a)) = listSum (l.map f) + listSum (l.map g)
  | [] => rfl
  | _ :: l => by
      have ih := listSum_map_add f g l
      simp only [List.map_cons, listSum]
      omega

private theorem listSum_map_sub {α : Type u} (f g : α → Int) :
    ∀ (l : List α),
      listSum (l.map (fun a => f a - g a)) = listSum (l.map f) - listSum (l.map g)
  | [] => rfl
  | _ :: l => by
      have ih := listSum_map_sub f g l
      simp only [List.map_cons, listSum]
      omega

private theorem listSum_map_le {α : Type u} (f g : α → Int) :
    ∀ (l : List α), (∀ a ∈ l, f a ≤ g a) → listSum (l.map f) ≤ listSum (l.map g)
  | [], _ => by simp [listSum]
  | a :: l, h => by
      have ha := h a (List.Mem.head _)
      have ih := listSum_map_le f g l (fun x hx => h x (List.Mem.tail _ hx))
      simp only [List.map_cons, listSum]
      omega

private theorem listSum_map_swap {α : Type u} {β : Type v} (f : α → β → Int) :
    ∀ (la : List α) (lb : List β),
      listSum (la.map fun a => listSum (lb.map fun b => f a b)) =
      listSum (lb.map fun b => listSum (la.map fun a => f a b))
  | [], lb => by
      simp only [List.map_nil, listSum]
      exact (listSum_map_zero lb).symm
  | a :: la, lb => by
      have ih := listSum_map_swap f la lb
      simp only [List.map_cons, listSum]
      rw [ih, ← listSum_map_add]

private theorem listSum_map_single {α : Type u} [DecidableEq α] (a : α) (v : Int) :
    ∀ {l : List α}, NoDup l → a ∈ l →
      listSum (l.map fun x => if x = a then v else 0) = v
  | [], .nil, hm => by cases hm
  | x :: l, .cons hnot hnd, hm => by
      simp only [List.map_cons, listSum]
      cases hm with
      | head =>
          have htl : listSum (l.map fun y => if y = a then v else 0) = 0 := by
            rw [listSum_map_congr _ (fun _ => (0 : Int)) l]
            · exact listSum_map_zero l
            · intro y hy
              have hya : y ≠ a := fun heq => hnot (heq ▸ hy)
              simp [hya]
          simp [htl]
      | tail _ htl =>
          have hxa : x ≠ a := fun heq => hnot (heq ▸ htl)
          have ih := listSum_map_single a v hnd htl
          simp [hxa, ih]

private theorem listSum_map_ite_bool {α : Type u} (p : α → Bool) :
    ∀ (l : List α),
      listSum (l.map fun a => if p a then (1 : Int) else 0) = (l.countP p : Int)
  | [] => rfl
  | a :: l => by
      have ih := listSum_map_ite_bool p l
      simp only [List.map_cons, listSum, countP_cons_b2n]
      unfold b2n
      cases p a <;> simp [ih] <;> omega

private theorem exists_pos_of_listSum_pos {α : Type u} (f : α → Int) :
    ∀ (l : List α), 0 < listSum (l.map f) → ∃ a ∈ l, 0 < f a
  | [], h => by simp [listSum] at h
  | a :: l, h => by
      simp only [List.map_cons, listSum] at h
      by_cases ha : 0 < f a
      · exact ⟨a, List.Mem.head _, ha⟩
      · have hl : 0 < listSum (l.map f) := by omega
        rcases exists_pos_of_listSum_pos f l hl with ⟨b, hb, hfb⟩
        exact ⟨b, List.Mem.tail _ hb, hfb⟩

private theorem listSum_neg_of_le_zero_and_exists_neg {α : Type u} (f : α → Int) :
    ∀ (l : List α),
      (∀ a ∈ l, f a ≤ 0) →
      (∃ a ∈ l, f a < 0) →
      listSum (l.map f) < 0
  | [], _, ⟨_, hm, _⟩ => by cases hm
  | x :: l, hle, ⟨a, ha, hfa⟩ => by
      simp only [List.map_cons, listSum]
      cases ha with
      | head =>
          have htl : listSum (l.map f) ≤ 0 := by
            have := listSum_map_le f (fun _ => (0 : Int)) l (fun y hy => hle y (List.Mem.tail _ hy))
            rw [listSum_map_zero] at this
            exact this
          omega
      | tail _ hmem =>
          have hx := hle x (List.Mem.head _)
          have ih := listSum_neg_of_le_zero_and_exists_neg f l
            (fun y hy => hle y (List.Mem.tail _ hy)) ⟨a, hmem, hfa⟩
          omega

private theorem exists_pos_of_listSum_eq_zero_and_exists_neg {α : Type u} (f : α → Int)
    (l : List α) (hzero : listSum (l.map f) = 0) (hneg : ∃ a ∈ l, f a < 0) :
    ∃ b ∈ l, 0 < f b := by
  by_cases h : ∃ b ∈ l, 0 < f b
  · exact h
  · exfalso
    have hle : ∀ a ∈ l, f a ≤ 0 := by
      intro a ha
      by_cases hpos : 0 < f a
      · exact False.elim (h ⟨a, ha, hpos⟩)
      · omega
    have hlt := listSum_neg_of_le_zero_and_exists_neg f l hle hneg
    omega

/-! ## 3. Unit-Capacity Flows & Cut-Flow Identity -/

/-- Net flow contribution of edge `e` leaving vertex `x`. Loops contribute `0`. -/
private def edgeFlowAt {n m : Nat} (G : Multigraph n m) (f : Fin m → Int)
    (x : Fin n) (e : Fin m) : Int :=
  (if G.u e = x then f e else 0) - (if G.v e = x then f e else 0)

/-- Total net flow leaving vertex `x`. -/
private def netOut {n m : Nat} (G : Multigraph n m) (f : Fin m → Int) (x : Fin n) : Int :=
  listSum ((List.finRange m).map (edgeFlowAt G f x))

/-- Net flow carried by edge `e` from `X` to `Xᶜ`. -/
private def cutFlow {n m : Nat} (G : Multigraph n m) (f : Fin m → Int)
    (X : Fin n → Bool) (e : Fin m) : Int :=
  (if X (G.u e) && !X (G.v e) then f e else 0) -
  (if !X (G.u e) && X (G.v e) then f e else 0)

/-- An integral unit-capacity `s`-`t` flow on `G` (`f e ∈ {-1, 0, 1}`, conserved outside `{s, t}`). -/
private structure UnitFlow {n m : Nat} (G : Multigraph n m) (s t : Fin n) where
  f : Fin m → Int
  bound : ∀ e : Fin m, f e = -1 ∨ f e = 0 ∨ f e = 1
  cons : ∀ x : Fin n, x ≠ s → x ≠ t → netOut G f x = 0

private def zeroFlow {n m : Nat} (G : Multigraph n m) (s t : Fin n) : UnitFlow G s t where
  f := fun _ => 0
  bound := fun _ => Or.inr (Or.inl rfl)
  cons := fun x _ _ => by
    unfold netOut edgeFlowAt
    rw [listSum_map_congr _ (fun _ => (0 : Int)) (List.finRange m)]
    · exact listSum_map_zero _
    · intro e _
      dsimp only
      split <;> split <;> omega

private theorem netOut_zeroFlow {n m : Nat} (G : Multigraph n m) (s t x : Fin n) :
    netOut G (zeroFlow G s t).f x = 0 := by
  unfold netOut zeroFlow edgeFlowAt
  rw [listSum_map_congr _ (fun _ => (0 : Int)) (List.finRange m)]
  · exact listSum_map_zero _
  · intro e _
    dsimp only
    split <;> split <;> omega

private theorem sum_edgeFlowAt_eq_cutFlow {n m : Nat} (G : Multigraph n m)
    (f : Fin m → Int) (X : Fin n → Bool) (e : Fin m) :
    listSum ((List.finRange n).map fun x => if X x then edgeFlowAt G f x e else 0) =
    cutFlow G f X e := by
  have hsplit :
      listSum ((List.finRange n).map fun x => if X x then edgeFlowAt G f x e else 0) =
      listSum ((List.finRange n).map fun x =>
        (if x = G.u e then (if X (G.u e) then f e else 0) else 0) -
        (if x = G.v e then (if X (G.v e) then f e else 0) else 0)) := by
    apply listSum_map_congr
    intro x _
    unfold edgeFlowAt
    by_cases hux : x = G.u e
    · subst hux
      by_cases hvx : G.u e = G.v e
      · rw [← hvx]
        cases X (G.u e) <;> simp
      · have hvx' : G.v e ≠ G.u e := fun h => hvx h.symm
        cases X (G.u e) <;> simp [hvx, hvx']
    · have hux' : G.u e ≠ x := fun h => hux h.symm
      by_cases hvx : x = G.v e
      · subst hvx
        cases X (G.v e) <;> simp [hux, hux']
      · have hvx' : G.v e ≠ x := fun h => hvx h.symm
        cases X x <;> simp [hux, hux', hvx, hvx']
  rw [hsplit, listSum_map_sub,
      listSum_map_single (G.u e) _ (noDup_finRange n) (mem_finRange_self _),
      listSum_map_single (G.v e) _ (noDup_finRange n) (mem_finRange_self _)]
  unfold cutFlow
  cases X (G.u e) <;> cases X (G.v e) <;> simp <;> omega

private theorem sum_netOut_eq_sum_cutFlow {n m : Nat} (G : Multigraph n m)
    (f : Fin m → Int) (X : Fin n → Bool) :
    listSum ((List.finRange n).map fun x => if X x then netOut G f x else 0) =
    listSum ((List.finRange m).map (cutFlow G f X)) := by
  have h1 :
      listSum ((List.finRange n).map fun x => if X x then netOut G f x else 0) =
      listSum ((List.finRange n).map fun x =>
        listSum ((List.finRange m).map fun e => if X x then edgeFlowAt G f x e else 0)) := by
    apply listSum_map_congr
    intro x _
    cases X x
    · change (0 : Int) = listSum ((List.finRange m).map (fun _ => (0 : Int)))
      exact (listSum_map_zero _).symm
    · rfl
  rw [h1, listSum_map_swap]
  apply listSum_map_congr
  intro e _
  exact sum_edgeFlowAt_eq_cutFlow G f X e

private theorem unitFlow_netOut_eq_sum_cutFlow {n m : Nat} {G : Multigraph n m} {s t : Fin n}
    (fl : UnitFlow G s t) (X : Fin n → Bool) (hs : X s = true) (ht : X t = false) :
    netOut G fl.f s = listSum ((List.finRange m).map (cutFlow G fl.f X)) := by
  rw [← sum_netOut_eq_sum_cutFlow G fl.f X]
  have hcongr :
      listSum ((List.finRange n).map fun x => if X x then netOut G fl.f x else 0) =
      listSum ((List.finRange n).map fun x => if x = s then netOut G fl.f s else 0) := by
    apply listSum_map_congr
    intro x _
    by_cases hxs : x = s
    · subst hxs
      simp [hs]
    · by_cases hxt : x = t
      · subst hxt
        simp [ht, hxs]
      · have h0 := fl.cons x hxs hxt
        simp [hxs, h0]
  rw [hcongr, listSum_map_single s _ (noDup_finRange n) (mem_finRange_self _)]

private theorem unitFlow_le_cutSize {n m : Nat} {G : Multigraph n m} {s t : Fin n}
    (fl : UnitFlow G s t) (X : Fin n → Bool) (hs : X s = true) (ht : X t = false) :
    netOut G fl.f s ≤ (G.cutSize X : Int) := by
  rw [unitFlow_netOut_eq_sum_cutFlow fl X hs ht]
  unfold Multigraph.cutSize
  rw [← listSum_map_ite_bool (G.crosses X) (List.finRange m)]
  apply listSum_map_le
  intro e _
  unfold cutFlow Multigraph.crosses
  rcases fl.bound e with hb | hb | hb <;>
    cases X (G.u e) <;> cases X (G.v e) <;> simp [hb] <;> omega

private theorem unitFlow_le_m {n m : Nat} {G : Multigraph n m} {s t : Fin n}
    (hst : s ≠ t) (fl : UnitFlow G s t) :
    netOut G fl.f s ≤ (m : Int) := by
  let X : Fin n → Bool := fun x => x == s
  have hs : X s = true := by simp [X]
  have ht : X t = false := by
    cases h : (t == s)
    · exact h
    · exact False.elim (hst (beq_iff_eq.mp h).symm)
  have h1 := unitFlow_le_cutSize fl X hs ht
  have h2 : G.cutSize X ≤ m := by
    unfold Multigraph.cutSize
    have hle := countP_le_length (G.crosses X) (List.finRange m)
    rw [length_finRange_self] at hle
    exact hle
  omega

private theorem unitFlow_eq_cutSize_of_saturated {n m : Nat} {G : Multigraph n m} {s t : Fin n}
    (fl : UnitFlow G s t) (X : Fin n → Bool) (hs : X s = true) (ht : X t = false)
    (hfwd : ∀ e : Fin m, X (G.u e) = true → X (G.v e) = false → fl.f e = 1)
    (hbwd : ∀ e : Fin m, X (G.u e) = false → X (G.v e) = true → fl.f e = -1) :
    netOut G fl.f s = (G.cutSize X : Int) := by
  rw [unitFlow_netOut_eq_sum_cutFlow fl X hs ht]
  unfold Multigraph.cutSize
  rw [← listSum_map_ite_bool (G.crosses X) (List.finRange m)]
  apply listSum_map_congr
  intro e _
  unfold cutFlow Multigraph.crosses
  cases hu : X (G.u e) <;> cases hv : X (G.v e)
  · simp
  · have := hbwd e hu hv
    simp [this] <;> omega
  · have := hfwd e hu hv
    simp [this] <;> omega
  · simp

/-! ## 4. Directed Steps, Directed Walks, Shortcutting & Flow Updates -/

/-- A directed traversal of edge `e`: `fwd = true` means `u e → v e`; `fwd = false` means `v e → u e`. -/
private structure DirStep (m : Nat) where
  e : Fin m
  fwd : Bool

private def DirStep.src {n m : Nat} (G : Multigraph n m) (st : DirStep m) : Fin n :=
  if st.fwd then G.u st.e else G.v st.e

private def DirStep.dst {n m : Nat} (G : Multigraph n m) (st : DirStep m) : Fin n :=
  if st.fwd then G.v st.e else G.u st.e

private def DirStep.delta {m : Nat} (st : DirStep m) : Int :=
  if st.fwd then 1 else -1

private def DirStep.rev {m : Nat} (st : DirStep m) : DirStep m :=
  ⟨st.e, !st.fwd⟩

private theorem dirStep_isLink {n m : Nat} (G : Multigraph n m) (st : DirStep m)
    {x : Fin n} (hsrc : st.src G = x) : G.isLink st.e x (st.dst G) := by
  rcases st with ⟨e, _ | _⟩
  · exact Or.inr ⟨rfl, hsrc⟩
  · exact Or.inl ⟨hsrc, rfl⟩

/-- `steps` forms a directed walk from `x` to `y` in `G`. -/
private def IsDirWalk {n m : Nat} (G : Multigraph n m) : Fin n → Fin n → List (DirStep m) → Prop
  | x, y, [] => x = y
  | x, y, st :: rest => st.src G = x ∧ IsDirWalk G (st.dst G) y rest

/-- Sequence of vertices visited by `steps` starting at `x`. -/
private def dirWalkVerts {n m : Nat} (G : Multigraph n m) : Fin n → List (DirStep m) → List (Fin n)
  | x, [] => [x]
  | x, st :: rest => x :: dirWalkVerts G (st.dst G) rest

private theorem dirWalkVerts_length {n m : Nat} (G : Multigraph n m) :
    ∀ (x : Fin n) (steps : List (DirStep m)),
      (dirWalkVerts G x steps).length = steps.length + 1
  | _, [] => rfl
  | _, _ :: rest => by
      simp [dirWalkVerts, dirWalkVerts_length G _ rest]

private theorem start_mem_dirWalkVerts {n m : Nat} (G : Multigraph n m)
    (x : Fin n) (steps : List (DirStep m)) :
    x ∈ dirWalkVerts G x steps := by
  cases steps with
  | nil => exact List.Mem.head _
  | cons _ _ => exact List.Mem.head _

private theorem dst_mem_dirWalkVerts {n m : Nat} (G : Multigraph n m) :
    ∀ {x y : Fin n} (steps : List (DirStep m)),
      IsDirWalk G x y steps → y ∈ dirWalkVerts G x steps
  | _, _, [], h => h ▸ List.Mem.head _
  | _, _, _ :: rest, ⟨_, hrest⟩ => List.Mem.tail _ (dst_mem_dirWalkVerts G rest hrest)

private theorem dirWalk_append {n m : Nat} (G : Multigraph n m) :
    ∀ {x y z : Fin n} (s1 s2 : List (DirStep m)),
      IsDirWalk G x y s1 → IsDirWalk G y z s2 → IsDirWalk G x z (s1 ++ s2)
  | _, _, _, [], _, h1, h2 => h1 ▸ h2
  | _, _, _, _ :: rest, s2, ⟨hsrc, hrest⟩, h2 =>
      ⟨hsrc, dirWalk_append G rest s2 hrest h2⟩

private theorem dirWalkVerts_append_singleton {n m : Nat} (G : Multigraph n m) :
    ∀ {x y : Fin n} (steps : List (DirStep m)) (st : DirStep m),
      IsDirWalk G x y steps → st.src G = y →
      dirWalkVerts G x (steps ++ [st]) = dirWalkVerts G x steps ++ [st.dst G]
  | _, _, [], _, hxy, _ => by
      subst hxy
      rfl
  | x, _, _ :: rest, st, ⟨_, hrest⟩, hsrc => by
      simp only [List.cons_append, dirWalkVerts]
      exact congrArg (x :: ·) (dirWalkVerts_append_singleton G rest st hrest hsrc)

private theorem dirWalk_srcs_append_dst {n m : Nat} (G : Multigraph n m) :
    ∀ {x y : Fin n} (steps : List (DirStep m)),
      IsDirWalk G x y steps →
      steps.map (DirStep.src G) ++ [y] = dirWalkVerts G x steps
  | _, _, [], h => by
      subst h
      rfl
  | x, y, st :: rest, ⟨hsrc, hrest⟩ => by
      simp only [List.map_cons, List.cons_append, dirWalkVerts, hsrc]
      exact congrArg (x :: ·) (dirWalk_srcs_append_dst G rest hrest)

private theorem step_endpoints_mem_dirWalkVerts {n m : Nat} (G : Multigraph n m) :
    ∀ {x y : Fin n} (steps : List (DirStep m)),
      IsDirWalk G x y steps →
      ∀ st ∈ steps, st.src G ∈ dirWalkVerts G x steps ∧ st.dst G ∈ dirWalkVerts G x steps
  | _, _, [], _, _, hm => by cases hm
  | x, y, st0 :: rest, ⟨hsrc, hrest⟩, st, hm => by
      cases hm with
      | head =>
          exact ⟨hsrc ▸ List.Mem.head _, List.Mem.tail _ (start_mem_dirWalkVerts G _ rest)⟩
      | tail _ htl =>
          have ⟨h1, h2⟩ := step_endpoints_mem_dirWalkVerts G rest hrest st htl
          exact ⟨List.Mem.tail _ h1, List.Mem.tail _ h2⟩

private theorem noDup_edges_of_noDup_verts {n m : Nat} (G : Multigraph n m) :
    ∀ {x y : Fin n} (steps : List (DirStep m)),
      IsDirWalk G x y steps →
      NoDup (dirWalkVerts G x steps) →
      NoDup (steps.map DirStep.e)
  | _, _, [], _, _ => .nil
  | x, y, st :: rest, ⟨hsrc, hrest⟩, .cons hnot hnd => by
      rw [List.map_cons]
      refine .cons ?_ (noDup_edges_of_noDup_verts G rest hrest hnd)
      intro hmem
      rcases List.mem_map.mp hmem with ⟨st', hst', heq⟩
      have ⟨h1, h2⟩ := step_endpoints_mem_dirWalkVerts G rest hrest st' hst'
      rcases st with ⟨e1, _ | _⟩ <;> rcases st' with ⟨e2, _ | _⟩ <;>
        simp [DirStep.src, DirStep.dst] at hsrc h1 h2 hnot heq
      · rw [heq, hsrc] at h1; exact hnot h1
      · rw [heq, hsrc] at h2; exact hnot h2
      · rw [heq, hsrc] at h2; exact hnot h2
      · rw [heq, hsrc] at h1; exact hnot h1

private theorem dropUntilVertex {n m : Nat} (G : Multigraph n m) (P : DirStep m → Prop) :
    ∀ {a y : Fin n} (steps : List (DirStep m)) (x : Fin n),
      IsDirWalk G a y steps →
      (∀ st ∈ steps, P st) →
      NoDup (dirWalkVerts G a steps) →
      x ∈ dirWalkVerts G a steps →
      ∃ suf : List (DirStep m),
        IsDirWalk G x y suf ∧
        (∀ st ∈ suf, P st) ∧
        NoDup (dirWalkVerts G x suf)
  | a, y, [], x, hay, _, _, hx => by
      cases hx with
      | head => exact ⟨[], hay, (fun _ hm => by cases hm), .cons (by simp) .nil⟩
      | tail _ hm => cases hm
  | a, y, st :: rest, x, ⟨hsrc, hrest⟩, hP, .cons hnot hnd, hx => by
      cases hx with
      | head => exact ⟨st :: rest, ⟨hsrc, hrest⟩, hP, .cons hnot hnd⟩
      | tail _ htl =>
          exact dropUntilVertex G P rest x hrest
            (fun s hs => hP s (List.Mem.tail _ hs)) hnd htl

private theorem shortcutDirWalk {n m : Nat} (G : Multigraph n m) (P : DirStep m → Prop) :
    ∀ {x y : Fin n} (steps : List (DirStep m)),
      IsDirWalk G x y steps →
      (∀ st ∈ steps, P st) →
      ∃ steps' : List (DirStep m),
        IsDirWalk G x y steps' ∧
        (∀ st ∈ steps', P st) ∧
        NoDup (dirWalkVerts G x steps')
  | x, y, [], hxy, _ =>
      ⟨[], hxy, (fun _ hm => by cases hm), .cons (by simp) .nil⟩
  | x, y, st :: rest, ⟨hsrc, hrest⟩, hP => by
      rcases shortcutDirWalk G P rest hrest (fun s hs => hP s (List.Mem.tail _ hs)) with
        ⟨rest', hwalk', hP', hnd'⟩
      by_cases hx : x ∈ dirWalkVerts G (st.dst G) rest'
      · exact dropUntilVertex G P rest' x hwalk' hP' hnd' hx
      · refine ⟨st :: rest', ⟨hsrc, hwalk'⟩, ?_, .cons hx hnd'⟩
        intro s hs
        cases hs with
        | head => exact hP st (List.Mem.head _)
        | tail _ hm => exact hP' s hm

/-- Reverse a list of directed steps into the opposite directed walk. -/
private def revSteps {m : Nat} (steps : List (DirStep m)) : List (DirStep m) :=
  (steps.map DirStep.rev).reverse

private theorem isDirWalk_revSteps {n m : Nat} (G : Multigraph n m) :
    ∀ {x y : Fin n} (steps : List (DirStep m)),
      IsDirWalk G x y steps → IsDirWalk G y x (revSteps steps)
  | _, _, [], h => h.symm
  | x, y, st :: rest, ⟨hsrc, hrest⟩ => by
      unfold revSteps
      rw [List.map_cons, List.reverse_cons]
      refine dirWalk_append G (revSteps rest) [st.rev] (isDirWalk_revSteps G rest hrest) ?_
      rcases st with ⟨e, _ | _⟩
      · exact ⟨rfl, hsrc⟩
      · exact ⟨rfl, hsrc⟩

private theorem map_e_revSteps {m : Nat} (steps : List (DirStep m)) :
    (revSteps steps).map DirStep.e = (steps.map DirStep.e).reverse := by
  unfold revSteps
  rw [List.map_reverse, List.map_map]
  rfl

/-- Convert a directed walk into an undirected `Walk` in `fullSubgraph G`. -/
private def dirWalkToWalk {n m : Nat} (G : Multigraph n m) :
    ∀ {x y : Fin n} (steps : List (DirStep m)),
      IsDirWalk G x y steps → Walk (fullSubgraph G) x y
  | _, _, [], h => h ▸ Walk.nil (H := fullSubgraph G) rfl
  | _, _, st :: rest, ⟨hsrc, hrest⟩ =>
      Walk.cons st.e rfl (dirStep_isLink G st hsrc) (dirWalkToWalk G rest hrest)

private theorem dirWalkToWalk_edgeList {n m : Nat} (G : Multigraph n m) :
    ∀ {x y : Fin n} (steps : List (DirStep m)) (h : IsDirWalk G x y steps),
      (dirWalkToWalk G steps h).edgeList = steps.map DirStep.e
  | _, _, [], h => by
      subst h
      rfl
  | _, _, st :: rest, ⟨hsrc, hrest⟩ => by
      simp [dirWalkToWalk, Walk.edgeList, dirWalkToWalk_edgeList G rest hrest]

private theorem dirWalkToWalk_avoidsTargetBeforeEnd {n m : Nat} (G : Multigraph n m) {t : Fin n} :
    ∀ {x : Fin n} (steps : List (DirStep m)) (h : IsDirWalk G x t steps),
      NoDup (dirWalkVerts G x steps) →
      (dirWalkToWalk G steps h).avoidsTargetBeforeEnd
  | _, [], h, _ => by
      subst h
      trivial
  | x, st :: rest, ⟨hsrc, hrest⟩, .cons hnot hnd => by
      refine ⟨?_, dirWalkToWalk_avoidsTargetBeforeEnd G rest hrest hnd⟩
      intro hxt
      subst hxt
      exact hnot (dst_mem_dirWalkVerts G rest hrest)

/-! ### Flow Updates Along Directed Walks -/

private def updateFlow {m : Nat} (f : Fin m → Int) (st : DirStep m) : Fin m → Int :=
  fun e => if e = st.e then f e + st.delta else f e

private def applySteps {m : Nat} (f : Fin m → Int) : List (DirStep m) → (Fin m → Int)
  | [] => f
  | st :: rest => applySteps (updateFlow f st) rest

private theorem netOut_updateFlow {n m : Nat} (G : Multigraph n m) (f : Fin m → Int)
    (st : DirStep m) (x : Fin n) :
    netOut G (updateFlow f st) x =
      netOut G f x + (if st.src G = x then 1 else 0) - (if st.dst G = x then 1 else 0) := by
  unfold netOut
  have hcongr :
      listSum ((List.finRange m).map (edgeFlowAt G (updateFlow f st) x)) =
      listSum ((List.finRange m).map fun e =>
        edgeFlowAt G f x e +
        (if e = st.e then
          (if st.src G = x then (1 : Int) else 0) - (if st.dst G = x then 1 else 0)
        else 0)) := by
    apply listSum_map_congr
    intro e _
    unfold edgeFlowAt updateFlow DirStep.src DirStep.dst DirStep.delta
    by_cases he : e = st.e
    · subst he
      cases st.fwd <;>
        by_cases hu : G.u st.e = x <;>
        by_cases hv : G.v st.e = x <;>
        simp [hu, hv] <;> omega
    · simp [he]
  rw [hcongr, listSum_map_add,
      listSum_map_single st.e _ (noDup_finRange m) (mem_finRange_self _)]
  omega

private theorem netOut_applySteps {n m : Nat} (G : Multigraph n m) :
    ∀ (f : Fin m → Int) {x y : Fin n} (steps : List (DirStep m)),
      IsDirWalk G x y steps →
      ∀ z : Fin n,
        netOut G (applySteps f steps) z =
          netOut G f z + (if x = z then 1 else 0) - (if y = z then 1 else 0)
  | f, x, y, [], hxy, z => by
      subst hxy
      simp [applySteps]
  | f, x, y, st :: rest, ⟨hsrc, hrest⟩, z => by
      simp only [applySteps]
      rw [netOut_applySteps G (updateFlow f st) rest hrest z, netOut_updateFlow G f st z, hsrc]
      omega

private theorem applySteps_eq_of_not_mem {m : Nat} :
    ∀ (f : Fin m → Int) (steps : List (DirStep m)) (e : Fin m),
      e ∉ steps.map DirStep.e → applySteps f steps e = f e
  | _, [], _, _ => rfl
  | f, st :: rest, e, hnot => by
      have hne : e ≠ st.e := fun heq => hnot (heq ▸ List.Mem.head _)
      have htl : e ∉ rest.map DirStep.e := fun hm => hnot (List.Mem.tail _ hm)
      simp only [applySteps]
      rw [applySteps_eq_of_not_mem (updateFlow f st) rest e htl]
      simp [updateFlow, hne]

private theorem applySteps_eq_of_mem {m : Nat} :
    ∀ (f : Fin m → Int) (steps : List (DirStep m)),
      NoDup (steps.map DirStep.e) →
      ∀ st ∈ steps, applySteps f steps st.e = f st.e + st.delta
  | _, [], _, _, hm => by cases hm
  | f, st0 :: rest, .cons hnot hnd, st, hm => by
      simp only [applySteps]
      cases hm with
      | head =>
          rw [applySteps_eq_of_not_mem (updateFlow f st0) rest st0.e hnot]
          simp [updateFlow]
      | tail _ htl =>
          have hne : st.e ≠ st0.e := fun heq =>
            hnot (heq ▸ List.mem_map.mpr ⟨st, htl, rfl⟩)
          rw [applySteps_eq_of_mem (updateFlow f st0) rest hnd st htl]
          simp [updateFlow, hne]

/-! ## 5. Residual Reachability & Unit-Capacity Ford–Fulkerson -/

/-- A directed step `st` has residual capacity under unit-capacity flow `f`. -/
private def IsResStep {m : Nat} (f : Fin m → Int) (st : DirStep m) : Prop :=
  (st.fwd = true ∧ f st.e ≤ 0) ∨ (st.fwd = false ∧ 0 ≤ f st.e)

/-- Decidable residual adjacency from `x` to `y`. -/
private def resAdj {n m : Nat} (G : Multigraph n m) (f : Fin m → Int) (x y : Fin n) : Bool :=
  (List.finRange m).any fun e =>
    ((G.u e == x) && (G.v e == y) && (if f e ≤ 0 then true else false)) ||
    ((G.v e == x) && (G.u e == y) && (if 0 ≤ f e then true else false))

private theorem resAdj_iff {n m : Nat} (G : Multigraph n m) (f : Fin m → Int) (x y : Fin n) :
    resAdj G f x y = true ↔
      ∃ st : DirStep m, st.src G = x ∧ st.dst G = y ∧ IsResStep f st := by
  unfold resAdj
  rw [any_eq_true_iff]
  constructor
  · rintro ⟨e, _, he⟩
    rcases (Bool.or_eq_true _ _).mp he with h1 | h2
    · have h1a := (Bool.and_eq_true _ _).mp h1
      have h1b := (Bool.and_eq_true _ _).mp h1a.1
      have hle : f e ≤ 0 := by
        by_cases h : f e ≤ 0
        · exact h
        · simp [h] at h1a
      exact ⟨⟨e, true⟩, beq_iff_eq.mp h1b.1, beq_iff_eq.mp h1b.2, Or.inl ⟨rfl, hle⟩⟩
    · have h2a := (Bool.and_eq_true _ _).mp h2
      have h2b := (Bool.and_eq_true _ _).mp h2a.1
      have hge : 0 ≤ f e := by
        by_cases h : 0 ≤ f e
        · exact h
        · simp [h] at h2a
      exact ⟨⟨e, false⟩, beq_iff_eq.mp h2b.1, beq_iff_eq.mp h2b.2, Or.inr ⟨rfl, hge⟩⟩
  · rintro ⟨st, hsrc, hdst, hres⟩
    refine ⟨st.e, mem_finRange_self st.e, ?_⟩
    rcases hres with ⟨hfwd, hle⟩ | ⟨hfwd, hge⟩
    · unfold DirStep.src at hsrc
      unfold DirStep.dst at hdst
      simp [hfwd] at hsrc hdst
      apply (Bool.or_eq_true _ _).mpr
      exact Or.inl (by simp [hsrc, hdst, hle])
    · unfold DirStep.src at hsrc
      unfold DirStep.dst at hdst
      simp [hfwd] at hsrc hdst
      apply (Bool.or_eq_true _ _).mpr
      exact Or.inr (by simp [hsrc, hdst, hge])

private def reachStep {n m : Nat} (G : Multigraph n m) (f : Fin m → Int)
    (R : Fin n → Bool) (y : Fin n) : Bool :=
  R y || (List.finRange n).any (fun x => R x && resAdj G f x y)

private def reachIter {n m : Nat} (G : Multigraph n m) (f : Fin m → Int)
    (s : Fin n) : Nat → (Fin n → Bool)
  | 0 => fun x => x == s
  | k + 1 => reachStep G f (reachIter G f s k)

private theorem reachIter_mono_step {n m : Nat} (G : Multigraph n m) (f : Fin m → Int)
    (s x : Fin n) (k : Nat) (h : reachIter G f s k x = true) :
    reachIter G f s (k + 1) x = true := by
  simp [reachIter, reachStep, h]

private theorem reachIter_mono {n m : Nat} (G : Multigraph n m) (f : Fin m → Int)
    (s x : Fin n) {k1 k2 : Nat} (hle : k1 ≤ k2) (h : reachIter G f s k1 x = true) :
    reachIter G f s k2 x = true := by
  induction hle with
  | refl => exact h
  | step _ ih => exact reachIter_mono_step G f s x _ ih

private theorem reachIter_self {n m : Nat} (G : Multigraph n m) (f : Fin m → Int)
    (s : Fin n) (k : Nat) : reachIter G f s k s = true :=
  reachIter_mono G f s s (Nat.zero_le k) (by simp [reachIter])

private theorem reachIter_sound {n m : Nat} (G : Multigraph n m) (f : Fin m → Int) (s : Fin n) :
    ∀ (k : Nat) (y : Fin n),
      reachIter G f s k y = true →
      ∃ steps : List (DirStep m), IsDirWalk G s y steps ∧ ∀ st ∈ steps, IsResStep f st
  | 0, y, hy => by
      have hys : y = s := beq_iff_eq.mp hy
      exact ⟨[], hys.symm, fun _ hm => by cases hm⟩
  | k + 1, y, hy => by
      unfold reachIter reachStep at hy
      rcases (Bool.or_eq_true _ _).mp hy with hprev | hstep
      · exact reachIter_sound G f s k y hprev
      · rcases (any_eq_true_iff _ _).mp hstep with ⟨x, _, hx⟩
        have hxa := (Bool.and_eq_true _ _).mp hx
        rcases reachIter_sound G f s k x hxa.1 with ⟨steps, hwalk, hres⟩
        rcases (resAdj_iff G f x y).mp hxa.2 with ⟨st, hsrc, hdst, hst⟩
        refine ⟨steps ++ [st], dirWalk_append G steps [st] hwalk ⟨hsrc, hdst⟩, ?_⟩
        intro s' hs'
        rcases List.mem_append.mp hs' with h1 | h2
        · exact hres s' h1
        · cases h2 with
          | head => exact hst
          | tail _ hm => cases hm

private theorem reachIter_complete_aux {n m : Nat} (G : Multigraph n m) (f : Fin m → Int)
    (s : Fin n) :
    ∀ {x y : Fin n} (steps : List (DirStep m)),
      IsDirWalk G x y steps →
      (∀ st ∈ steps, IsResStep f st) →
      ∀ (k : Nat), reachIter G f s k x = true →
        reachIter G f s (k + steps.length) y = true
  | _, _, [], hxy, _, k, hx => by
      subst hxy
      simpa using hx
  | x, y, st :: rest, ⟨hsrc, hrest⟩, hres, k, hx => by
      have hstep : reachIter G f s (k + 1) (st.dst G) = true := by
        unfold reachIter reachStep
        apply (Bool.or_eq_true _ _).mpr
        right
        apply (any_eq_true_iff _ _).mpr
        refine ⟨x, mem_finRange_self x, ?_⟩
        apply (Bool.and_eq_true _ _).mpr
        refine ⟨hx, (resAdj_iff G f x (st.dst G)).mpr ⟨st, hsrc, rfl, hres st (List.Mem.head _)⟩⟩
      have ih := reachIter_complete_aux G f s rest hrest
        (fun s' hs' => hres s' (List.Mem.tail _ hs')) (k + 1) hstep
      have hlen : k + (st :: rest).length = k + 1 + rest.length := by
        simp [List.length_cons]
        omega
      rw [hlen]
      exact ih

private theorem reachIter_closed {n m : Nat} (G : Multigraph n m) (f : Fin m → Int)
    (s x y : Fin n) (hx : reachIter G f s n x = true) (hxy : resAdj G f x y = true) :
    reachIter G f s n y = true := by
  rcases reachIter_sound G f s n x hx with ⟨steps, hwalk, hres⟩
  rcases shortcutDirWalk G (IsResStep f) steps hwalk hres with ⟨p, hwalk_p, hres_p, hnd_p⟩
  rcases (resAdj_iff G f x y).mp hxy with ⟨st, hsrc, hdst, hst⟩
  have hlen_verts : (dirWalkVerts G s p).length ≤ n := by
    have hle := (noDup_subset_length_le_and_surj hnd_p (noDup_finRange n)
      (fun v _ => mem_finRange_self v)).1
    rw [length_finRange_self] at hle
    exact hle
  rw [dirWalkVerts_length] at hlen_verts
  let q := p ++ [st]
  have hwalk_q : IsDirWalk G s y q := dirWalk_append G p [st] hwalk_p ⟨hsrc, hdst⟩
  have hres_q : ∀ s' ∈ q, IsResStep f s' := by
    intro s' hs'
    rcases List.mem_append.mp hs' with h1 | h2
    · exact hres_p s' h1
    · cases h2 with
      | head => exact hst
      | tail _ hm => cases hm
  have hreach_q := reachIter_complete_aux G f s q hwalk_q hres_q 0 (reachIter_self G f s 0)
  have hqlen : 0 + q.length ≤ n := by
    simp [q, List.length_append]
    omega
  exact reachIter_mono G f s y hqlen hreach_q

private theorem augment_unitFlow {n m : Nat} {G : Multigraph n m} {s t : Fin n}
    (hst : s ≠ t) (fl : UnitFlow G s t)
    (steps : List (DirStep m))
    (hwalk : IsDirWalk G s t steps)
    (hres : ∀ st ∈ steps, IsResStep fl.f st)
    (hnd : NoDup (steps.map DirStep.e)) :
    ∃ fl' : UnitFlow G s t, netOut G fl'.f s = netOut G fl.f s + 1 := by
  let f' := applySteps fl.f steps
  have hbound : ∀ e : Fin m, f' e = -1 ∨ f' e = 0 ∨ f' e = 1 := by
    intro e
    by_cases hmem : e ∈ steps.map DirStep.e
    · rcases List.mem_map.mp hmem with ⟨st, hst_mem, hste⟩
      subst hste
      have heq := applySteps_eq_of_mem fl.f steps hnd st hst_mem
      change applySteps fl.f steps st.e = -1 ∨ applySteps fl.f steps st.e = 0 ∨
             applySteps fl.f steps st.e = 1
      rw [heq]
      rcases hres st hst_mem with ⟨hfwd, hle⟩ | ⟨hfwd, hge⟩
      · unfold DirStep.delta
        rw [hfwd]
        simp only [ite_true]
        rcases fl.bound st.e with h | h | h <;> omega
      · unfold DirStep.delta
        rw [hfwd]
        simp only [Bool.false_eq_true, ite_false]
        rcases fl.bound st.e with h | h | h <;> omega
    · change applySteps fl.f steps e = -1 ∨ applySteps fl.f steps e = 0 ∨
             applySteps fl.f steps e = 1
      rw [applySteps_eq_of_not_mem fl.f steps e hmem]
      exact fl.bound e
  have hcons : ∀ x : Fin n, x ≠ s → x ≠ t → netOut G f' x = 0 := by
    intro x hxs hxt
    have hnet := netOut_applySteps G fl.f steps hwalk x
    have h0 := fl.cons x hxs hxt
    have hsx : s ≠ x := fun h => hxs h.symm
    have htx : t ≠ x := fun h => hxt h.symm
    simp [f', hnet, h0, hsx, htx] <;> omega
  refine ⟨⟨f', hbound, hcons⟩, ?_⟩
  have hnet := netOut_applySteps G fl.f steps hwalk s
  have hts : t ≠ s := fun h => hst h.symm
  simp [f', hnet, hts] <;> omega

private theorem fordFulkerson_step {n m : Nat} (G : Multigraph n m)
    (s t : Fin n) (hst : s ≠ t) (L : Nat)
    (hcut : ∀ X : Fin n → Bool, X s = true → X t = false → L ≤ G.cutSize X)
    (fl : UnitFlow G s t) :
    (L : Int) ≤ netOut G fl.f s ∨
    ∃ fl1 : UnitFlow G s t, netOut G fl1.f s = netOut G fl.f s + 1 := by
  let R := reachIter G fl.f s n
  cases hRt : R t with
  | false =>
      have hRs : R s = true := reachIter_self G fl.f s n
      have hsat_fwd : ∀ e : Fin m, R (G.u e) = true → R (G.v e) = false → fl.f e = 1 := by
        intro e hu hv
        have hnotle : ¬ (fl.f e ≤ 0) := by
          intro hle
          have hadj : resAdj G fl.f (G.u e) (G.v e) = true :=
            (resAdj_iff G fl.f (G.u e) (G.v e)).mpr
              ⟨⟨e, true⟩, rfl, rfl, Or.inl ⟨rfl, hle⟩⟩
          have hv' : R (G.v e) = true := reachIter_closed G fl.f s (G.u e) (G.v e) hu hadj
          rw [hv'] at hv
          cases hv
        rcases fl.bound e with h | h | h <;> omega
      have hsat_bwd : ∀ e : Fin m, R (G.u e) = false → R (G.v e) = true → fl.f e = -1 := by
        intro e hu hv
        have hnotge : ¬ (0 ≤ fl.f e) := by
          intro hge
          have hadj : resAdj G fl.f (G.v e) (G.u e) = true :=
            (resAdj_iff G fl.f (G.v e) (G.u e)).mpr
              ⟨⟨e, false⟩, rfl, rfl, Or.inr ⟨rfl, hge⟩⟩
          have hu' : R (G.u e) = true := reachIter_closed G fl.f s (G.v e) (G.u e) hv hadj
          rw [hu'] at hu
          cases hu
        rcases fl.bound e with h | h | h <;> omega
      have heq := unitFlow_eq_cutSize_of_saturated fl R hRs hRt hsat_fwd hsat_bwd
      have hL := hcut R hRs hRt
      exact Or.inl (by omega)
  | true =>
      rcases reachIter_sound G fl.f s n t hRt with ⟨steps, hwalk, hres⟩
      rcases shortcutDirWalk G (IsResStep fl.f) steps hwalk hres with
        ⟨p, hwalk_p, hres_p, hnd_p⟩
      have hnd_e := noDup_edges_of_noDup_verts G p hwalk_p hnd_p
      exact Or.inr (augment_unitFlow hst fl p hwalk_p hres_p hnd_e)

private theorem fordFulkerson_aux {n m : Nat} (G : Multigraph n m)
    (s t : Fin n) (hst : s ≠ t) (L : Nat)
    (hcut : ∀ X : Fin n → Bool, X s = true → X t = false → L ≤ G.cutSize X)
    (k : Nat) :
    ∀ (fl : UnitFlow G s t),
      (m : Int) - netOut G fl.f s ≤ (k : Int) →
      ∃ fl' : UnitFlow G s t, (L : Int) ≤ netOut G fl'.f s := by
  induction k with
  | zero =>
      intro fl hrem
      rcases fordFulkerson_step G s t hst L hcut fl with hge | ⟨fl1, hval1⟩
      · exact ⟨fl, hge⟩
      · have hle := unitFlow_le_m hst fl1
        omega
  | succ k ih =>
      intro fl hrem
      rcases fordFulkerson_step G s t hst L hcut fl with hge | ⟨fl1, hval1⟩
      · exact ⟨fl, hge⟩
      · exact ih fl1 (by omega)

private theorem exists_unitFlow_ge_L {n m : Nat} (G : Multigraph n m)
    (s t : Fin n) (hst : s ≠ t) (L : Nat)
    (hcut : ∀ X : Fin n → Bool, X s = true → X t = false → L ≤ G.cutSize X) :
    ∃ fl : UnitFlow G s t, (L : Int) ≤ netOut G fl.f s := by
  refine fordFulkerson_aux G s t hst L hcut m (zeroFlow G s t) ?_
  rw [netOut_zeroFlow]
  omega

/-! ## 6. Flow Decomposition Into Edge-Disjoint Simple Walks -/

/-- Zero out flow on all loops; preserves `netOut` identically at every vertex. -/
private def zeroLoops {n m : Nat} (G : Multigraph n m) (f : Fin m → Int) : Fin m → Int :=
  fun e => if G.u e = G.v e then 0 else f e

private theorem edgeFlowAt_zeroLoops {n m : Nat} (G : Multigraph n m)
    (f : Fin m → Int) (x : Fin n) (e : Fin m) :
    edgeFlowAt G (zeroLoops G f) x e = edgeFlowAt G f x e := by
  unfold edgeFlowAt zeroLoops
  by_cases huv : G.u e = G.v e
  · rw [huv]
    split <;> simp <;> omega
  · simp [huv]

private theorem netOut_zeroLoops {n m : Nat} (G : Multigraph n m)
    (f : Fin m → Int) (x : Fin n) :
    netOut G (zeroLoops G f) x = netOut G f x := by
  unfold netOut
  apply listSum_map_congr
  intro e _
  exact edgeFlowAt_zeroLoops G f x e

private def zeroLoopsFlow {n m : Nat} {G : Multigraph n m} {s t : Fin n}
    (fl : UnitFlow G s t) : UnitFlow G s t where
  f := zeroLoops G fl.f
  bound := fun e => by
    unfold zeroLoops
    by_cases huv : G.u e = G.v e
    · simp [huv]
    · simp [huv, fl.bound e]
  cons := fun x hxs hxt => by
    rw [netOut_zeroLoops]
    exact fl.cons x hxs hxt

/-- `st` carries `+1` unit of active flow along its direction (`f st.e = st.delta`). -/
private def IsFlowStep {m : Nat} (f : Fin m → Int) (st : DirStep m) : Prop :=
  f st.e = st.delta

private theorem isFlowStep_ne_zero {m : Nat} {f : Fin m → Int} {st : DirStep m}
    (h : IsFlowStep f st) : f st.e ≠ 0 := by
  rcases st with ⟨e, _ | _⟩ <;> simp [IsFlowStep, DirStep.delta] at h ⊢ <;> omega

private theorem noDup_edges_of_noDup_srcs_flow {n m : Nat} (G : Multigraph n m)
    (f : Fin m → Int) :
    ∀ (steps : List (DirStep m)),
      NoDup (steps.map (DirStep.src G)) →
      (∀ st ∈ steps, IsFlowStep f st) →
      NoDup (steps.map DirStep.e)
  | [], _, _ => .nil
  | st :: rest, .cons hnot hnd, hfl => by
      rw [List.map_cons]
      refine .cons ?_ (noDup_edges_of_noDup_srcs_flow G f rest hnd
        (fun s hs => hfl s (List.Mem.tail _ hs)))
      intro hmem
      rcases List.mem_map.mp hmem with ⟨st', hst', heq⟩
      have hf1 := hfl st (List.Mem.head _)
      have hf2 := hfl st' (List.Mem.tail _ hst')
      unfold IsFlowStep DirStep.delta at hf1 hf2
      cases hfwd : st.fwd <;> cases hfwd' : st'.fwd
      · have hsrc : st.src G = st'.src G := by
          unfold DirStep.src
          simp [hfwd, hfwd', heq]
        exact hnot (hsrc ▸ List.mem_map.mpr ⟨st', hst', rfl⟩)
      · simp [hfwd, hfwd', heq] at hf1 hf2
        omega
      · simp [hfwd, hfwd', heq] at hf1 hf2
        omega
      · have hsrc : st.src G = st'.src G := by
          unfold DirStep.src
          simp [hfwd, hfwd', heq]
        exact hnot (hsrc ▸ List.mem_map.mpr ⟨st', hst', rfl⟩)

private theorem exists_flowStep_of_edgeFlowAt_pos {n m : Nat} {G : Multigraph n m}
    {s t : Fin n} (fl : UnitFlow G s t) (x : Fin n) (e : Fin m)
    (hpos : 0 < edgeFlowAt G fl.f x e) :
    ∃ st : DirStep m, st.src G = x ∧ IsFlowStep fl.f st := by
  unfold edgeFlowAt at hpos
  by_cases hu : G.u e = x <;> by_cases hv : G.v e = x
  · simp [hu, hv] at hpos
  · simp [hu, hv] at hpos
    have hf1 : fl.f e = 1 := by rcases fl.bound e with h | h | h <;> omega
    exact ⟨⟨e, true⟩, hu, hf1⟩
  · simp [hu, hv] at hpos
    have hf1 : fl.f e = -1 := by rcases fl.bound e with h | h | h <;> omega
    exact ⟨⟨e, false⟩, hv, hf1⟩
  · simp [hu, hv] at hpos

private theorem exists_out_flowStep_at_source {n m : Nat} {G : Multigraph n m}
    {s t : Fin n} (fl : UnitFlow G s t) (hpos : 0 < netOut G fl.f s) :
    ∃ st : DirStep m, st.src G = s ∧ IsFlowStep fl.f st := by
  rcases exists_pos_of_listSum_pos (edgeFlowAt G fl.f s) (List.finRange m) hpos with
    ⟨e, _, he⟩
  exact exists_flowStep_of_edgeFlowAt_pos fl s e he

private theorem exists_out_flowStep_at_internal {n m : Nat} {G : Multigraph n m}
    {s t : Fin n} (fl : UnitFlow G s t)
    (hloopless : ∀ e : Fin m, G.u e = G.v e → fl.f e = 0)
    (x : Fin n) (hxs : x ≠ s) (hxt : x ≠ t)
    (st_in : DirStep m) (hdst : st_in.dst G = x) (hfl : IsFlowStep fl.f st_in) :
    ∃ st : DirStep m, st.src G = x ∧ IsFlowStep fl.f st := by
  have hne_uv : G.u st_in.e ≠ G.v st_in.e := by
    intro huv
    exact isFlowStep_ne_zero hfl (hloopless st_in.e huv)
  have hneg : edgeFlowAt G fl.f x st_in.e < 0 := by
    unfold edgeFlowAt
    unfold DirStep.dst at hdst
    unfold IsFlowStep DirStep.delta at hfl
    cases hfwd : st_in.fwd
    · simp [hfwd] at hdst hfl
      have hvx : G.v st_in.e ≠ x := fun h => hne_uv (hdst.trans h.symm)
      simp [hdst, hvx, hfl] <;> omega
    · simp [hfwd] at hdst hfl
      have hux : G.u st_in.e ≠ x := fun h => hne_uv (h.trans hdst.symm)
      simp [hux, hdst, hfl] <;> omega
  have h0 := fl.cons x hxs hxt
  rcases exists_pos_of_listSum_eq_zero_and_exists_neg (edgeFlowAt G fl.f x)
    (List.finRange m) h0 ⟨st_in.e, mem_finRange_self _, hneg⟩ with ⟨e, _, he⟩
  exact exists_flowStep_of_edgeFlowAt_pos fl x e he

private theorem exists_last_step_of_ne {n m : Nat} (G : Multigraph n m) :
    ∀ {x y : Fin n} (steps : List (DirStep m)),
      IsDirWalk G x y steps → x ≠ y →
      ∃ st ∈ steps, st.dst G = y
  | _, _, [], hxy, hne => False.elim (hne hxy)
  | _, y, [st], ⟨_, hdst⟩, _ => ⟨st, List.Mem.head _, hdst⟩
  | _, y, st :: st2 :: rest, ⟨_, hrest⟩, _ => by
      by_cases h : st.dst G = y
      · exact ⟨st, List.Mem.head _, h⟩
      · rcases exists_last_step_of_ne G (st2 :: rest) hrest h with ⟨st', hm, hdst⟩
        exact ⟨st', List.Mem.tail _ hm, hdst⟩

/-- One greedy step in the active flow graph from `(cur, acc)`:
either reaches `t` (producing a vertex-simple active `s → t` path),
or revisits a vertex in `acc` (producing a nonempty edge-simple active cycle),
or extends `acc` by one new vertex `≠ t`. -/
private theorem greedy_flow_step {n m : Nat} {G : Multigraph n m}
    {s t : Fin n} (fl : UnitFlow G s t)
    (hloopless : ∀ e : Fin m, G.u e = G.v e → fl.f e = 0)
    (hpos : 0 < netOut G fl.f s)
    (cur : Fin n) (acc : List (DirStep m))
    (hwalk : IsDirWalk G s cur acc)
    (hfl : ∀ st ∈ acc, IsFlowStep fl.f st)
    (hnd : NoDup (dirWalkVerts G s acc))
    (hnot_t : ∀ v ∈ dirWalkVerts G s acc, v ≠ t) :
    (∃ P : List (DirStep m),
      IsDirWalk G s t P ∧ (∀ st ∈ P, IsFlowStep fl.f st) ∧ NoDup (dirWalkVerts G s P)) ∨
    (∃ x : Fin n, ∃ C : List (DirStep m),
      C ≠ [] ∧ IsDirWalk G x x C ∧ (∀ st ∈ C, IsFlowStep fl.f st) ∧
      NoDup (C.map DirStep.e)) ∨
    (∃ (nxt : Fin n) (acc' : List (DirStep m)),
      IsDirWalk G s nxt acc' ∧
      (∀ st ∈ acc', IsFlowStep fl.f st) ∧
      NoDup (dirWalkVerts G s acc') ∧
      (∀ v ∈ dirWalkVerts G s acc', v ≠ t) ∧
      (dirWalkVerts G s acc').length = (dirWalkVerts G s acc).length + 1) := by
  have hout : ∃ st : DirStep m, st.src G = cur ∧ IsFlowStep fl.f st := by
    by_cases hcs : cur = s
    · subst hcs
      exact exists_out_flowStep_at_source fl hpos
    · have hct : cur ≠ t := hnot_t cur (dst_mem_dirWalkVerts G acc hwalk)
      rcases exists_last_step_of_ne G acc hwalk (fun h => hcs h.symm) with
        ⟨st_in, hm_in, hdst_in⟩
      exact exists_out_flowStep_at_internal fl hloopless cur hcs hct
        st_in hdst_in (hfl st_in hm_in)
  rcases hout with ⟨st_out, hsrc_out, hfl_out⟩
  let nxt := st_out.dst G
  by_cases hnt : nxt = t
  · left
    refine ⟨acc ++ [st_out], dirWalk_append G acc [st_out] hwalk ⟨hsrc_out, hnt⟩, ?_, ?_⟩
    · intro st' hst'
      rcases List.mem_append.mp hst' with h1 | h2
      · exact hfl st' h1
      · cases h2 with
        | head => exact hfl_out
        | tail _ hm => cases hm
    · rw [dirWalkVerts_append_singleton G acc st_out hwalk hsrc_out]
      refine noDup_append_singleton hnd ?_
      intro hmem
      exact hnot_t nxt hmem hnt
  · by_cases hmem_nxt : nxt ∈ dirWalkVerts G s acc
    · right; left
      rcases dropUntilVertex G (IsFlowStep fl.f) acc nxt hwalk hfl hnd hmem_nxt with
        ⟨suf, hwalk_suf, hfl_suf, hnd_suf⟩
      let C := suf ++ [st_out]
      refine ⟨nxt, C, ?_, dirWalk_append G suf [st_out] hwalk_suf ⟨hsrc_out, rfl⟩, ?_, ?_⟩
      · intro hnil
        have hlen := congrArg List.length hnil
        simp [C] at hlen
      · intro st' hst'
        rcases List.mem_append.mp hst' with h1 | h2
        · exact hfl_suf st' h1
        · cases h2 with
          | head => exact hfl_out
          | tail _ hm => cases hm
      · apply noDup_edges_of_noDup_srcs_flow G fl.f C
        · have hsrcs : C.map (DirStep.src G) = dirWalkVerts G nxt suf := by
            simp only [C, List.map_append, List.map_cons, List.map_nil, hsrc_out]
            exact dirWalk_srcs_append_dst G suf hwalk_suf
          rw [hsrcs]
          exact hnd_suf
        · intro st' hst'
          rcases List.mem_append.mp hst' with h1 | h2
          · exact hfl_suf st' h1
          · cases h2 with
            | head => exact hfl_out
            | tail _ hm => cases hm
    · right; right
      let acc' := acc ++ [st_out]
      have hwalk' : IsDirWalk G s nxt acc' :=
        dirWalk_append G acc [st_out] hwalk ⟨hsrc_out, rfl⟩
      have hfl' : ∀ st' ∈ acc', IsFlowStep fl.f st' := by
        intro st' hst'
        rcases List.mem_append.mp hst' with h1 | h2
        · exact hfl st' h1
        · cases h2 with
          | head => exact hfl_out
          | tail _ hm => cases hm
      have hverts' : dirWalkVerts G s acc' = dirWalkVerts G s acc ++ [nxt] :=
        dirWalkVerts_append_singleton G acc st_out hwalk hsrc_out
      have hnd' : NoDup (dirWalkVerts G s acc') := by
        rw [hverts']
        exact noDup_append_singleton hnd hmem_nxt
      have hnot_t' : ∀ v ∈ dirWalkVerts G s acc', v ≠ t := by
        rw [hverts']
        intro v hv
        rcases List.mem_append.mp hv with h1 | h2
        · exact hnot_t v h1
        · cases h2 with
          | head => exact hnt
          | tail _ hm => cases hm
      have hlen' : (dirWalkVerts G s acc').length = (dirWalkVerts G s acc).length + 1 := by
        rw [hverts', List.length_append]
        rfl
      exact ⟨nxt, acc', hwalk', hfl', hnd', hnot_t', hlen'⟩

/-- Greedy walk in the active flow graph from `s`: extracts either a vertex-simple
active `s → t` path or a nonempty edge-simple active cycle. -/
private theorem find_flow_path_or_cycle_aux {n m : Nat} {G : Multigraph n m}
    {s t : Fin n} (fl : UnitFlow G s t)
    (hloopless : ∀ e : Fin m, G.u e = G.v e → fl.f e = 0)
    (hpos : 0 < netOut G fl.f s) (k : Nat) :
    ∀ (cur : Fin n) (acc : List (DirStep m)),
      IsDirWalk G s cur acc →
      (∀ st ∈ acc, IsFlowStep fl.f st) →
      NoDup (dirWalkVerts G s acc) →
      (∀ v ∈ dirWalkVerts G s acc, v ≠ t) →
      n ≤ (dirWalkVerts G s acc).length + k →
      (∃ P : List (DirStep m),
        IsDirWalk G s t P ∧ (∀ st ∈ P, IsFlowStep fl.f st) ∧ NoDup (dirWalkVerts G s P)) ∨
      (∃ x : Fin n, ∃ C : List (DirStep m),
        C ≠ [] ∧ IsDirWalk G x x C ∧ (∀ st ∈ C, IsFlowStep fl.f st) ∧
        NoDup (C.map DirStep.e)) := by
  induction k with
  | zero =>
      intro cur acc hwalk hfl hnd hnot_t hfuel
      rcases greedy_flow_step fl hloopless hpos cur acc hwalk hfl hnd hnot_t with
        hP | hC | ⟨_, acc', _, _, hnd', _, hlen'⟩
      · exact Or.inl hP
      · exact Or.inr hC
      · exfalso
        have hle := (noDup_subset_length_le_and_surj hnd' (noDup_finRange n)
          (fun v _ => mem_finRange_self v)).1
        rw [length_finRange_self] at hle
        omega
  | succ k ih =>
      intro cur acc hwalk hfl hnd hnot_t hfuel
      rcases greedy_flow_step fl hloopless hpos cur acc hwalk hfl hnd hnot_t with
        hP | hC | ⟨nxt, acc', hwalk', hfl', hnd', hnot_t', hlen'⟩
      · exact Or.inl hP
      · exact Or.inr hC
      · exact ih nxt acc' hwalk' hfl' hnd' hnot_t' (by omega)

/-- Number of edges carrying nonzero flow. -/
private def flowSupport {m : Nat} (f : Fin m → Int) : Nat :=
  (List.finRange m).countP (fun e => if f e = 0 then false else true)

private theorem countP_pos_of_exists {α : Type u} (p : α → Bool) :
    ∀ (l : List α), (∃ a ∈ l, p a = true) → 0 < l.countP p
  | [], ⟨_, hm, _⟩ => by cases hm
  | x :: l, ⟨a, ha, hpa⟩ => by
      rw [countP_cons_b2n]
      unfold b2n
      cases ha with
      | head =>
          rw [hpa]
          simp only [ite_true]
          omega
      | tail _ htl =>
          have ih := countP_pos_of_exists p l ⟨a, htl, hpa⟩
          cases p x <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega

private theorem flowSupport_pos_of_netOut_pos {n m : Nat} {G : Multigraph n m}
    {s t : Fin n} (fl : UnitFlow G s t) (hpos : 0 < netOut G fl.f s) :
    0 < flowSupport fl.f := by
  rcases exists_out_flowStep_at_source fl hpos with ⟨st, _, hfl⟩
  unfold flowSupport
  apply countP_pos_of_exists
  refine ⟨st.e, mem_finRange_self _, ?_⟩
  have hnz := isFlowStep_ne_zero hfl
  simp [hnz]

private def subFlow {m : Nat} (f : Fin m → Int) (steps : List (DirStep m)) : Fin m → Int :=
  applySteps f (revSteps steps)

private theorem subtract_flowSteps_props {n m : Nat} {G : Multigraph n m} {s t : Fin n}
    (fl : UnitFlow G s t)
    (hloopless : ∀ e : Fin m, G.u e = G.v e → fl.f e = 0)
    (steps : List (DirStep m))
    (hfl : ∀ st ∈ steps, IsFlowStep fl.f st)
    (hnd : NoDup (steps.map DirStep.e)) :
    (∀ e : Fin m, e ∈ steps.map DirStep.e → subFlow fl.f steps e = 0) ∧
    (∀ e : Fin m, e ∉ steps.map DirStep.e → subFlow fl.f steps e = fl.f e) ∧
    (∀ e : Fin m, subFlow fl.f steps e = -1 ∨ subFlow fl.f steps e = 0 ∨ subFlow fl.f steps e = 1) ∧
    (∀ e : Fin m, G.u e = G.v e → subFlow fl.f steps e = 0) ∧
    (steps ≠ [] → flowSupport (subFlow fl.f steps) < flowSupport fl.f) := by
  have hnd_rev : NoDup ((revSteps steps).map DirStep.e) := by
    rw [map_e_revSteps]
    exact noDup_reverse hnd
  have hzero_mem : ∀ e : Fin m, e ∈ steps.map DirStep.e → subFlow fl.f steps e = 0 := by
    intro e he
    rcases List.mem_map.mp he with ⟨st, hst, hste⟩
    subst hste
    have hmem_rev : st.rev ∈ revSteps steps := by
      unfold revSteps
      exact List.mem_reverse.mpr (List.mem_map.mpr ⟨st, hst, rfl⟩)
    have heq := applySteps_eq_of_mem fl.f (revSteps steps) hnd_rev st.rev hmem_rev
    have hf := hfl st hst
    unfold subFlow
    have hre : st.rev.e = st.e := rfl
    rw [← hre, heq]
    unfold IsFlowStep DirStep.delta DirStep.rev at *
    cases hfwd : st.fwd <;> simp [hfwd] at hf ⊢ <;> omega
  have hkeep : ∀ e : Fin m, e ∉ steps.map DirStep.e → subFlow fl.f steps e = fl.f e := by
    intro e he
    unfold subFlow
    apply applySteps_eq_of_not_mem fl.f (revSteps steps) e
    rw [map_e_revSteps]
    intro hmem
    exact he (List.mem_reverse.mp hmem)
  have hbound : ∀ e : Fin m,
      subFlow fl.f steps e = -1 ∨ subFlow fl.f steps e = 0 ∨ subFlow fl.f steps e = 1 := by
    intro e
    by_cases he : e ∈ steps.map DirStep.e
    · exact Or.inr (Or.inl (hzero_mem e he))
    · rw [hkeep e he]
      exact fl.bound e
  have hloop' : ∀ e : Fin m, G.u e = G.v e → subFlow fl.f steps e = 0 := by
    intro e huv
    by_cases he : e ∈ steps.map DirStep.e
    · exact hzero_mem e he
    · rw [hkeep e he]
      exact hloopless e huv
  have hsup : steps ≠ [] → flowSupport (subFlow fl.f steps) < flowSupport fl.f := by
    intro hne
    cases steps with
    | nil => exact False.elim (hne rfl)
    | cons st0 rest =>
        unfold flowSupport
        apply countP_lt_of_imp_exists
        · intro e _ hq
          by_cases he : e ∈ (st0 :: rest).map DirStep.e
          · rw [hzero_mem e he] at hq
            simp at hq
          · rw [hkeep e he] at hq
            exact hq
        · refine ⟨st0.e, mem_finRange_self _, ?_, ?_⟩
          · have hnz := isFlowStep_ne_zero (hfl st0 (List.Mem.head _))
            simp [hnz]
          · have hz := hzero_mem st0.e (List.Mem.head _)
            simp [hz]
  exact ⟨hzero_mem, hkeep, hbound, hloop', hsup⟩

private theorem flow_decomposition_aux {n m : Nat} (G : Multigraph n m)
    (s t : Fin n) (hst : s ≠ t) (sup : Nat) :
    ∀ (L : Nat) (fl : UnitFlow G s t),
      (∀ e : Fin m, G.u e = G.v e → fl.f e = 0) →
      (L : Int) ≤ netOut G fl.f s →
      flowSupport fl.f ≤ sup →
      ∃ P : Fin L → Walk (fullSubgraph G) s t,
        (∀ i : Fin L, NoDup (P i).edgeList) ∧
        (∀ i : Fin L, (P i).avoidsTargetBeforeEnd) ∧
        (∀ i : Fin L, ∀ e ∈ (P i).edgeList, fl.f e ≠ 0) ∧
        (∀ i j : Fin L, i ≠ j → ∀ e : Fin m, e ∈ (P i).edgeList → e ∉ (P j).edgeList) := by
  induction sup with
  | zero =>
      intro L fl _ hL hsup
      cases L with
      | zero =>
          exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
            fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
      | succ L' =>
          have hpos : 0 < netOut G fl.f s := by omega
          have hsup_pos := flowSupport_pos_of_netOut_pos fl hpos
          omega
  | succ sup' ih =>
      intro L fl hloopless hL hsup
      cases L with
      | zero =>
          exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
            fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
      | succ L' =>
          have hpos : 0 < netOut G fl.f s := by omega
          have hres := find_flow_path_or_cycle_aux fl hloopless hpos n s []
            rfl (fun _ hm => by cases hm) (.cons (by simp) .nil)
            (fun v hv => by cases hv with | head => exact hst | tail _ hm => cases hm)
            (by simp [dirWalkVerts])
          rcases hres with ⟨P0, hwalk_P0, hfl_P0, hnd_P0⟩ | ⟨x, C, hCne, hwalk_C, hfl_C, hnd_C⟩
          · have hnd_e0 : NoDup (P0.map DirStep.e) :=
              noDup_edges_of_noDup_verts G P0 hwalk_P0 hnd_P0
            have hP0_ne : P0 ≠ [] := by
              intro hnil
              subst hnil
              exact hst hwalk_P0
            have ⟨hzero, hkeep, hbound', hloop', hsup_lt⟩ :=
              subtract_flowSteps_props fl hloopless P0 hfl_P0 hnd_e0
            have hwalk_rev : IsDirWalk G t s (revSteps P0) := isDirWalk_revSteps G P0 hwalk_P0
            have hcons' : ∀ z : Fin n, z ≠ s → z ≠ t → netOut G (subFlow fl.f P0) z = 0 := by
              intro z hzs hzt
              have hnet := netOut_applySteps G fl.f (revSteps P0) hwalk_rev z
              have h0 := fl.cons z hzs hzt
              have hsz : s ≠ z := fun h => hzs h.symm
              have htz : t ≠ z := fun h => hzt h.symm
              unfold subFlow
              simp [hnet, h0, hsz, htz] <;> omega
            let fl' : UnitFlow G s t := ⟨subFlow fl.f P0, hbound', hcons'⟩
            have hval' : netOut G fl'.f s = netOut G fl.f s - 1 := by
              have hnet := netOut_applySteps G fl.f (revSteps P0) hwalk_rev s
              have hts : t ≠ s := fun h => hst h.symm
              change netOut G (applySteps fl.f (revSteps P0)) s = netOut G fl.f s - 1
              simp [hnet, hts] <;> omega
            have hsup' : flowSupport fl'.f ≤ sup' := by
              change flowSupport (subFlow fl.f P0) ≤ sup'
              have := hsup_lt hP0_ne
              omega
            rcases ih L' fl' hloop' (by omega) hsup' with
              ⟨P', hnd', hav', hsupp', hdisj'⟩
            let w0 : Walk (fullSubgraph G) s t := dirWalkToWalk G P0 hwalk_P0
            have hw0_edges : w0.edgeList = P0.map DirStep.e :=
              dirWalkToWalk_edgeList G P0 hwalk_P0
            have hw0_nd : NoDup w0.edgeList := hw0_edges ▸ hnd_e0
            have hw0_av : w0.avoidsTargetBeforeEnd :=
              dirWalkToWalk_avoidsTargetBeforeEnd G P0 hwalk_P0 hnd_P0
            have hw0_supp : ∀ e ∈ w0.edgeList, fl.f e ≠ 0 := by
              intro e he
              rw [hw0_edges] at he
              rcases List.mem_map.mp he with ⟨st, hst_mem, hste⟩
              subst hste
              exact isFlowStep_ne_zero (hfl_P0 st hst_mem)
            let P : Fin (L' + 1) → Walk (fullSubgraph G) s t := fun i =>
              if h : i.val = 0 then w0 else P' ⟨i.val - 1, by omega⟩
            refine ⟨P, ?_, ?_, ?_, ?_⟩
            · intro i
              simp only [P]
              split
              · exact hw0_nd
              · exact hnd' _
            · intro i
              simp only [P]
              split
              · exact hw0_av
              · exact hav' _
            · intro i e he
              simp only [P] at he
              split at he
              · exact hw0_supp e he
              · have hnz := hsupp' _ e he
                by_cases hmem : e ∈ P0.map DirStep.e
                · exact False.elim (hnz (hzero e hmem))
                · rw [← hkeep e hmem]
                  exact hnz
            · intro i j hij e hei hej
              simp only [P] at hei hej
              split at hei
              · rename_i hi0
                split at hej
                · rename_i hj0
                  exact hij (Fin.ext (by omega))
                · have hnz := hsupp' _ e hej
                  rw [hw0_edges] at hei
                  exact hnz (hzero e hei)
              · rename_i hi0
                split at hej
                · have hnz := hsupp' _ e hei
                  rw [hw0_edges] at hej
                  exact hnz (hzero e hej)
                · rename_i hj0
                  have hij' : (⟨i.val - 1, by omega⟩ : Fin L') ≠ ⟨j.val - 1, by omega⟩ := by
                    intro heq
                    apply hij
                    apply Fin.ext
                    have := congrArg Fin.val heq
                    simp at this
                    omega
                  exact hdisj' _ _ hij' e hei hej
          · have ⟨hzero, hkeep, hbound', hloop', hsup_lt⟩ :=
              subtract_flowSteps_props fl hloopless C hfl_C hnd_C
            have hwalk_rev : IsDirWalk G x x (revSteps C) := isDirWalk_revSteps G C hwalk_C
            have hnet_eq : ∀ z : Fin n, netOut G (subFlow fl.f C) z = netOut G fl.f z := by
              intro z
              have hnet := netOut_applySteps G fl.f (revSteps C) hwalk_rev z
              unfold subFlow
              rw [hnet]
              omega
            let fl' : UnitFlow G s t :=
              ⟨subFlow fl.f C, hbound', fun z hzs hzt => by rw [hnet_eq]; exact fl.cons z hzs hzt⟩
            have hsup' : flowSupport fl'.f ≤ sup' := by
              change flowSupport (subFlow fl.f C) ≤ sup'
              have := hsup_lt hCne
              omega
            have hL' : ((L' + 1 : Nat) : Int) ≤ netOut G fl'.f s := by
              change ((L' + 1 : Nat) : Int) ≤ netOut G (subFlow fl.f C) s
              rw [hnet_eq s]
              exact hL
            rcases ih (L' + 1) fl' hloop' hL' hsup' with
              ⟨P, hnd, hav, hsupp, hdisj⟩
            refine ⟨P, hnd, hav, ?_, hdisj⟩
            intro i e he
            have hnz := hsupp i e he
            by_cases hmem : e ∈ C.map DirStep.e
            · exact False.elim (hnz (hzero e hmem))
            · rw [← hkeep e hmem]
              exact hnz

/-! ## 7. Main Exported Theorems -/

/-- **Menger's Edge-Connectivity Theorem for Multigraphs**:
If every `(s, t)`-cut in `G` has size at least `L` (with `s ≠ t`), then there exist
`L` pairwise edge-disjoint edge-simple walks from `s` to `t` that never visit `t`
before their final vertex. -/
theorem menger_edge_disjoint_walks {n m : Nat} (G : Multigraph n m)
    (s t : Fin n) (hst : s ≠ t) (L : Nat)
    (hcut : ∀ X : Fin n → Bool, X s = true → X t = false → L ≤ G.cutSize X) :
    ∃ P : Fin L → Walk (fullSubgraph G) s t,
      (∀ i : Fin L, NoDup (P i).edgeList) ∧
      (∀ i : Fin L, (P i).avoidsTargetBeforeEnd) ∧
      (∀ i j : Fin L, i ≠ j → ∀ e : Fin m, e ∈ (P i).edgeList → e ∉ (P j).edgeList) := by
  rcases exists_unitFlow_ge_L G s t hst L hcut with ⟨fl, hval⟩
  let fl0 := zeroLoopsFlow fl
  have hloopless : ∀ e : Fin m, G.u e = G.v e → fl0.f e = 0 := by
    intro e huv
    simp [fl0, zeroLoopsFlow, zeroLoops, huv]
  have hval0 : (L : Int) ≤ netOut G fl0.f s := by
    change (L : Int) ≤ netOut G (zeroLoops G fl.f) s
    rw [netOut_zeroLoops]
    exact hval
  rcases flow_decomposition_aux G s t hst (flowSupport fl0.f) L fl0 hloopless hval0 (Nat.le_refl _) with
    ⟨P, hnd, hav, _, hdisj⟩
  exact ⟨P, hnd, hav, hdisj⟩

/-- Helper data extracted by stripping the final edge incident to `t` from a walk
that avoids `t` before its end. -/
private structure StrippedWalk {n m : Nat} (G : Multigraph n m) (x t : Fin n)
    (w : Walk (fullSubgraph G) x t) where
  lastEdge : Fin m
  crossesTarget : G.crosses (fun v => v == t) lastEdge = true
  prefixWalk : Walk (avoidVertSubgraph G t) x (nonTargetEndpoint G t lastEdge)
  lastMem : lastEdge ∈ w.edgeList
  prefixSub : ∀ e' : Fin m, e' ∈ prefixWalk.edgeList → e' ∈ w.edgeList

private theorem crosses_target_of_isLink {n m : Nat} (G : Multigraph n m)
    {x t : Fin n} {e : Fin m} (hxt : x ≠ t) (hlink : G.isLink e x t) :
    G.crosses (fun v => v == t) e = true := by
  unfold Multigraph.crosses
  have hxbeq : (x == t) = false := by
    cases h : (x == t)
    · rfl
    · exact False.elim (hxt (beq_iff_eq.mp h))
  rcases hlink with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · simp [hu, hv, hxbeq]
  · simp [hu, hv, hxbeq]

private theorem nonTargetEndpoint_of_isLink {n m : Nat} (G : Multigraph n m)
    {x t : Fin n} {e : Fin m} (hxt : x ≠ t) (hlink : G.isLink e x t) :
    x = nonTargetEndpoint G t e := by
  unfold nonTargetEndpoint
  have hxbeq : (x == t) = false := by
    cases h : (x == t)
    · rfl
    · exact False.elim (hxt (beq_iff_eq.mp h))
  rcases hlink with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · rw [hu, hxbeq]
    simp
  · rw [hu, hv]
    simp

private def stripLastEdge {n m : Nat} (G : Multigraph n m) {t : Fin n} :
    ∀ {x : Fin n} (w : Walk (fullSubgraph G) x t),
      x ≠ t → w.avoidsTargetBeforeEnd → StrippedWalk G x t w
  | _, .nil _, hxt, _ => False.elim (hxt rfl)
  | x, .cons (y := y) e _ hlink rest, hxt, hav =>
      let hav_rest := hav.2
      if hyt : y = t then
        let hlink_t : G.isLink e x t := hyt ▸ hlink
        let hcross : G.crosses (fun v => v == t) e = true :=
          crosses_target_of_isLink G hxt hlink_t
        let hnte : x = nonTargetEndpoint G t e :=
          nonTargetEndpoint_of_isLink G hxt hlink_t
        let hx_mem : (avoidVertSubgraph G t).verts x = true :=
          fin_bne_eq_true.mpr hxt
        let pw : Walk (avoidVertSubgraph G t) x (nonTargetEndpoint G t e) :=
          (Walk.nil (H := avoidVertSubgraph G t) hx_mem).castDst hnte
        { lastEdge := e
          crossesTarget := hcross
          prefixWalk := pw
          lastMem := List.Mem.head _
          prefixSub := fun e' he' => by
            rw [Walk.castDst_edgeList] at he'
            cases he' }
      else
        let sub := stripLastEdge G rest hyt hav_rest
        let he_mem : (avoidVertSubgraph G t).edges e = true := by
          unfold avoidVertSubgraph
          apply (Bool.and_eq_true _ _).mpr
          rcases hlink with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · exact ⟨fin_bne_eq_true.mpr (hu ▸ hxt), fin_bne_eq_true.mpr (hv ▸ hyt)⟩
          · exact ⟨fin_bne_eq_true.mpr (hu ▸ hyt), fin_bne_eq_true.mpr (hv ▸ hxt)⟩
        { lastEdge := sub.lastEdge
          crossesTarget := sub.crossesTarget
          prefixWalk := Walk.cons e he_mem hlink sub.prefixWalk
          lastMem := List.Mem.tail _ sub.lastMem
          prefixSub := fun e' he' => by
            cases he' with
            | head => exact List.Mem.head _
            | tail _ htl => exact List.Mem.tail _ (sub.prefixSub e' htl) }

/-- **Singleton-Shore Boundary Path Corollary**:
When `t` has degree `L` (`G.cutSize (fun x => x == t) = L`) and every `(s, t)`-cut has size
at least `L`, every edge `e` incident to `t` (non-loop) is paired with a walk in `G - t` from `s`
to the other endpoint of `e`, such that distinct incident edges get edge-disjoint walks. -/
theorem menger_boundary_paths {n m : Nat} (G : Multigraph n m)
    (s t : Fin n) (hst : s ≠ t) (L : Nat)
    (hcut : ∀ X : Fin n → Bool, X s = true → X t = false → L ≤ G.cutSize X)
    (hdeg : G.cutSize (fun x => x == t) = L) :
    ∃ Q : (e : Fin m) → G.crosses (fun x => x == t) e = true →
          Walk (avoidVertSubgraph G t) s (nonTargetEndpoint G t e),
      ∀ e1 he1 e2 he2, e1 ≠ e2 →
        ∀ e' : Fin m, e' ∈ (Q e1 he1).edgeList → e' ∉ (Q e2 he2).edgeList := by
  rcases menger_edge_disjoint_walks G s t hst L hcut with ⟨P, _, hav, hdisj⟩
  let stripped : ∀ i : Fin L, StrippedWalk G s t (P i) :=
    fun i => stripLastEdge G (P i) hst (hav i)
  let lastE : Fin L → Fin m := fun i => (stripped i).lastEdge
  have hlast_inj : ∀ i j : Fin L, lastE i = lastE j → i = j := by
    intro i j heq
    by_cases hij : i = j
    · exact hij
    · exfalso
      have hmi : lastE i ∈ (P i).edgeList := (stripped i).lastMem
      have hmj : lastE i ∈ (P j).edgeList := heq ▸ (stripped j).lastMem
      exact hdisj i j hij (lastE i) hmi hmj
  let imgList : List (Fin m) := (List.finRange L).map lastE
  let cutList : List (Fin m) := G.cutEdges (fun x => x == t)
  have hnd_img : NoDup imgList := noDup_map_inj lastE hlast_inj (noDup_finRange L)
  have hnd_cut : NoDup cutList := noDup_filter _ (noDup_finRange m)
  have hsub : ∀ e ∈ imgList, e ∈ cutList := by
    intro e he
    rcases List.mem_map.mp he with ⟨i, _, rfl⟩
    exact List.mem_filter.mpr ⟨mem_finRange_self _, (stripped i).crossesTarget⟩
  have hlen_eq : imgList.length = cutList.length := by
    simp only [imgList, List.length_map, length_finRange_self]
    rw [Multigraph.cutEdges_length_eq_cutSize, hdeg]
  have hsurj : ∀ e : Fin m, G.crosses (fun x => x == t) e = true →
      ∃ i ∈ List.finRange L, (lastE i == e) = true := by
    intro e he
    have he_cut : e ∈ cutList := List.mem_filter.mpr ⟨mem_finRange_self e, he⟩
    have he_img : e ∈ imgList :=
      (noDup_subset_length_le_and_surj hnd_img hnd_cut hsub).2 hlen_eq e he_cut
    rcases List.mem_map.mp he_img with ⟨i, hi, hie⟩
    exact ⟨i, hi, beq_iff_eq.mpr hie⟩
  let idxOf : (e : Fin m) → G.crosses (fun x => x == t) e = true → Fin L :=
    fun e he => (findInList (fun i => lastE i == e) (List.finRange L) (hsurj e he)).val
  have hidxOf : ∀ (e : Fin m) (he : G.crosses (fun x => x == t) e = true),
      lastE (idxOf e he) = e := by
    intro e he
    exact beq_iff_eq.mp (findInList (fun i => lastE i == e) (List.finRange L) (hsurj e he)).property
  let Q : (e : Fin m) → G.crosses (fun x => x == t) e = true →
      Walk (avoidVertSubgraph G t) s (nonTargetEndpoint G t e) :=
    fun e he =>
      (stripped (idxOf e he)).prefixWalk.castDst
        (congrArg (nonTargetEndpoint G t) (hidxOf e he))
  refine ⟨Q, ?_⟩
  intro e1 he1 e2 he2 hne e' he1' he2'
  have hi_ne : idxOf e1 he1 ≠ idxOf e2 he2 := by
    intro heq
    apply hne
    rw [← hidxOf e1 he1, ← hidxOf e2 he2, heq]
  have hm1 : e' ∈ (P (idxOf e1 he1)).edgeList := by
    simp only [Q, Walk.castDst_edgeList] at he1'
    exact (stripped (idxOf e1 he1)).prefixSub e' he1'
  have hm2 : e' ∈ (P (idxOf e2 he2)).edgeList := by
    simp only [Q, Walk.castDst_edgeList] at he2'
    exact (stripped (idxOf e2 he2)).prefixSub e' he2'
  exact hdisj (idxOf e1 he1) (idxOf e2 he2) hi_ne e' hm1 hm2

end Kriesell
