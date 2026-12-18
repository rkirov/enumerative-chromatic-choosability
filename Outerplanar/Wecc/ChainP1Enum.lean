/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.ChainP1Check
import Outerplanar.Wecc.ChainP1Sound

/-!
# Theorem CH₁ for small `k`: the structures

A chain-type configuration on `k` colours has a *structure*: the numbers `M t` of its paths of
each type `t = (n, a, b)` and of its loops (`t = (0, 1, 1)`). `stOf (TyL k) M` lists them, and
its role table is the role table of the configuration (`nRole_eq_Nst`, `RLc_eq_Est`). Every
structure is produced by the enumeration `gen (TyL k) k` (`stOf_mem_gen`), and passes the budget
test `nS + nF ≤ k`.

## Provenance

A device of this formalization of Lemma D (`ai_research_notes/k24free/FABLE_CHAINS.md`, §2.2;
refereed CORRECT in `ai_research_notes/k24free/REFEREE_CHAINS.md`).

Formalized by Claude.
-/

namespace Outerplanar.Wecc

open Finset

/-- The number of colours of a chain type. -/
def tySize (t : ℕ × Bool × Bool) : ℕ := if t.1 = 0 then 1 else t.1

/-- The chain types of at most `k` colours: the loop, then the paths by length. -/
def TyL (k : ℕ) : List (ℕ × Bool × Bool) :=
  (0, true, true) :: (List.range k).flatMap fun n =>
    [(n + 1, false, false), (n + 1, false, true), (n + 1, true, false), (n + 1, true, true)]

/-- All structures on `left` colours with types from `ts`. -/
def gen : List (ℕ × Bool × Bool) → ℕ → List SType
  | [], left => if left = 0 then [[]] else []
  | t :: ts, left => (List.range (left / tySize t + 1)).flatMap fun j =>
      (gen ts (left - j * tySize t)).map fun st => if j = 0 then st else (t, j) :: st

/-- The structures passing the budget test. -/
def genF (k : ℕ) : List SType :=
  (gen (TyL k) k).filter fun st => decide (nS (Est st) (Nst st) + nF (Est st) (Nst st) ≤ k)

/-- The structure of the multiplicities `M`. -/
def stOf (ts : List (ℕ × Bool × Bool)) (M : ℕ × Bool × Bool → ℕ) : SType :=
  ts.filterMap fun t => if M t = 0 then none else some (t, M t)

theorem tySize_pos (t : ℕ × Bool × Bool) : 0 < tySize t := by
  unfold tySize; split_ifs <;> omega

/-- **The enumeration is complete.** -/
theorem stOf_mem_gen (M : ℕ × Bool × Bool → ℕ) :
    ∀ (ts : List (ℕ × Bool × Bool)) (left : ℕ), (ts.map fun t => M t * tySize t).sum = left →
      stOf ts M ∈ gen ts left := by
  intro ts
  induction ts with
  | nil => intro left h; simp [stOf, gen, ← h]
  | cons t ts ih =>
    intro left h
    simp only [List.map_cons, List.sum_cons] at h
    simp only [gen, List.mem_flatMap, List.mem_range, List.mem_map]
    have hs := tySize_pos t
    refine ⟨M t, ?_, stOf ts M, ih _ (by rw [← h, Nat.add_sub_cancel_left]), ?_⟩
    · rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le hs]; omega
    · by_cases h0 : M t = 0 <;> simp [stOf, h0]

/-! ### The role table of a structure -/

/-- The roles of one chain type. -/
def rolesOf (x : (ℕ × Bool × Bool) × ℕ) : List Role :=
  if x.1.1 = 0 then [loopRole] else (List.range x.1.1).map fun i => (x.1.1, x.1.2.1, x.1.2.2, i)

/-- The type of a role. -/
def tyOf (ρ : Role) : ℕ × Bool × Bool := (ρ.1, ρ.2.1, ρ.2.2.1)

theorem roleList_cons (x : (ℕ × Bool × Bool) × ℕ) (st : SType) :
    roleList (x :: st) = rolesOf x ++ roleList st := by
  simp [roleList, rolesOf, List.flatMap_cons]

theorem roleList_nil : roleList [] = [] := rfl

/-- Types are well formed: the only type of length `0` is the loop. -/
def TyOK (ts : List (ℕ × Bool × Bool)) : Prop := ∀ t ∈ ts, t.1 = 0 → t = (0, true, true)

theorem tyOf_of_mem_rolesOf {x : (ℕ × Bool × Bool) × ℕ} (hx : x.1.1 = 0 → x.1 = (0, true, true))
    {ρ : Role} (h : ρ ∈ rolesOf x) : tyOf ρ = x.1 := by
  unfold rolesOf at h
  split_ifs at h with h0
  · rw [List.mem_singleton] at h; rw [h, hx h0]; rfl
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 h; rfl

theorem mem_stOf {ts : List (ℕ × Bool × Bool)} {M : ℕ × Bool × Bool → ℕ}
    {x : (ℕ × Bool × Bool) × ℕ} : x ∈ stOf ts M ↔ x.1 ∈ ts ∧ M x.1 ≠ 0 ∧ x.2 = M x.1 := by
  unfold stOf
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨t, ht, h⟩
    split_ifs at h with h0
    obtain rfl := Option.some.inj h
    exact ⟨ht, h0, rfl⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨x.1, h1, ?_⟩
    rw [ite_eq_right h2, ← h3]

theorem multOf_stOf {ts : List (ℕ × Bool × Bool)} (hts : ts.Nodup) (M : ℕ × Bool × Bool → ℕ)
    (t : ℕ × Bool × Bool) : multOf (stOf ts M) t = if t ∈ ts then M t else 0 := by
  induction ts with
  | nil => simp [multOf, stOf]
  | cons t' ts ih =>
    rw [List.nodup_cons] at hts
    have ih' := ih hts.2
    unfold multOf stOf at ih' ⊢
    rw [List.filterMap_cons]
    by_cases h0 : M t' = 0
    · rw [ite_eq_left h0]
      simp only at ih' ⊢
      rw [ih']
      by_cases e : t = t'
      · subst e; simp [hts.1, h0]
      · simp [e]
    · rw [ite_eq_right h0]
      by_cases e : t' = t
      · subst e; simp
      · simp only [List.find?_cons, e, decide_false]
        rw [ih']
        simp [Ne.symm e]

theorem Nst_stOf {ts : List (ℕ × Bool × Bool)} (hts : ts.Nodup) (hok : TyOK ts)
    (M : ℕ × Bool × Bool → ℕ) {x : (ℕ × Bool × Bool) × ℕ} (hx : x ∈ stOf ts M) {ρ : Role}
    (hρ : ρ ∈ rolesOf x) : Nst (stOf ts M) ρ = x.2 := by
  obtain ⟨h1, -, h3⟩ := mem_stOf.1 hx
  have hty := tyOf_of_mem_rolesOf (fun h => hok _ h1 h) hρ
  unfold Nst
  unfold rolesOf at hρ
  split_ifs at hρ with h0
  · rw [List.mem_singleton] at hρ
    subst hρ
    have e : x.1 = (0, true, true) := hok _ h1 h0
    simp only [loopRole, ↓reduceIte, multOf_stOf hts, ← e, h1, h3]
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hρ
    rw [List.mem_range] at hi
    simp only [h0, ↓reduceIte, hi, multOf_stOf hts]
    have : ((x.1.1, x.1.2.1, x.1.2.2) : ℕ × Bool × Bool) = x.1 := rfl
    rw [this, ite_eq_left h1, h3]

theorem mem_roleList {st : SType} {ρ : Role} : ρ ∈ roleList st ↔ ∃ x ∈ st, ρ ∈ rolesOf x := by
  induction st with
  | nil => simp [roleList_nil]
  | cons x st ih => simp [roleList_cons, ih]

/-- **Roles present are the roles with colours.** -/
theorem mem_roleList_iff {ts : List (ℕ × Bool × Bool)} (hts : ts.Nodup) (hok : TyOK ts)
    (M : ℕ × Bool × Bool → ℕ) (ρ : Role) :
    ρ ∈ roleList (stOf ts M) ↔ 0 < Nst (stOf ts M) ρ := by
  rw [mem_roleList]
  constructor
  · rintro ⟨x, hx, hρ⟩
    rw [Nst_stOf hts hok M hx hρ, (mem_stOf.1 hx).2.2]
    exact Nat.pos_of_ne_zero (mem_stOf.1 hx).2.1
  · intro h
    unfold Nst at h
    split_ifs at h with h0 h1 h2
    · rw [multOf_stOf hts] at h
      split_ifs at h with h3
      · refine ⟨((0, true, true), M (0, true, true)), mem_stOf.2 ⟨h3, h.ne', rfl⟩, ?_⟩
        simp [rolesOf, h1]
      · exact absurd h (lt_irrefl 0)
    · exact absurd h (lt_irrefl 0)
    · rw [multOf_stOf hts] at h
      split_ifs at h with h3
      · refine ⟨((ρ.1, ρ.2.1, ρ.2.2.1), M (ρ.1, ρ.2.1, ρ.2.2.1)),
          mem_stOf.2 ⟨h3, h.ne', rfl⟩, ?_⟩
        simp only [rolesOf, h0, ↓reduceIte, List.mem_map, List.mem_range]
        exact ⟨ρ.2.2.2, h2, rfl⟩
      · exact absurd h (lt_irrefl 0)
    · exact absurd h (lt_irrefl 0)

theorem rolesOf_nodup (x : (ℕ × Bool × Bool) × ℕ) : (rolesOf x).Nodup := by
  unfold rolesOf
  split_ifs
  · simp
  · refine List.Nodup.map (fun i j h => ?_) List.nodup_range
    simp only [Prod.mk.injEq] at h
    exact h.2.2.2

theorem roleList_nodup {ts : List (ℕ × Bool × Bool)} (hts : ts.Nodup) (hok : TyOK ts)
    (M : ℕ × Bool × Bool → ℕ) : (roleList (stOf ts M)).Nodup := by
  unfold roleList
  rw [List.nodup_flatMap]
  refine ⟨fun x _ => ?_, ?_⟩
  · have := rolesOf_nodup x
    unfold rolesOf at this
    exact this
  · unfold stOf
    rw [List.pairwise_filterMap]
    refine (List.Pairwise.imp_of_mem (fun {a b} ha hb hab => ?_) hts)
    intro x hx y hy
    split_ifs at hx hy
    obtain rfl := Option.some.inj hx
    obtain rfl := Option.some.inj hy
    intro ρ h1 h2
    have e1 := tyOf_of_mem_rolesOf (x := (a, M a)) (fun h => hok _ ha h) h1
    have e2 := tyOf_of_mem_rolesOf (x := (b, M b)) (fun h => hok _ hb h) h2
    exact hab (e1.symm.trans e2)

theorem length_rolesOf (x : (ℕ × Bool × Bool) × ℕ) : (rolesOf x).length = tySize x.1 := by
  unfold rolesOf tySize; split_ifs <;> simp

theorem sum_roleList (f : Role → ℕ) :
    ∀ st : SType, (∀ x ∈ st, ∀ ρ ∈ rolesOf x, f ρ = x.2) →
      ((roleList st).map f).sum = (st.map fun x => tySize x.1 * x.2).sum := by
  intro st
  induction st with
  | nil => intro _; rfl
  | cons x st ih =>
    intro h
    rw [roleList_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    congr 1
    rw [List.map_congr_left (h x List.mem_cons_self), List.map_const', List.sum_replicate,
      length_rolesOf, smul_eq_mul]

theorem sum_stOf (M : ℕ × Bool × Bool → ℕ) : ∀ ts : List (ℕ × Bool × Bool),
    ((stOf ts M).map fun x => tySize x.1 * x.2).sum = (ts.map fun t => M t * tySize t).sum := by
  intro ts
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    unfold stOf at ih ⊢
    rw [List.filterMap_cons, List.map_cons, List.sum_cons, ← ih]
    by_cases h0 : M t = 0
    · simp [h0]
    · simp [h0, mul_comm]

theorem sum_rolesOf {ts : List (ℕ × Bool × Bool)} (hts : ts.Nodup) (hok : TyOK ts)
    (M : ℕ × Bool × Bool → ℕ) :
    ∑ ρ ∈ Est (stOf ts M), Nst (stOf ts M) ρ = (ts.map fun t => M t * tySize t).sum := by
  unfold Est
  rw [List.sum_toFinset _ (roleList_nodup hts hok M), sum_roleList _ _
    (fun x hx ρ hρ => Nst_stOf hts hok M hx hρ), sum_stOf]

/-! ### The list of types -/

theorem mem_TyL {k : ℕ} {t : ℕ × Bool × Bool} :
    t ∈ TyL k ↔ t = (0, true, true) ∨ (1 ≤ t.1 ∧ t.1 ≤ k) := by
  rcases t with ⟨n, a, b⟩
  simp only [TyL, List.mem_cons, List.mem_flatMap, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro (h | ⟨m, hm, h⟩)
    · exact Or.inl h
    · right
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
      rcases h with h | h | h | h <;> omega
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · right
      refine ⟨n - 1, by omega, ?_⟩
      have e : n - 1 + 1 = n := by omega
      cases a <;> cases b <;> simp [e]

theorem TyL_ok (k : ℕ) : TyOK (TyL k) := by
  intro t ht h0
  rcases mem_TyL.1 ht with h | h
  · exact h
  · omega

theorem TyL_nodup (k : ℕ) : (TyL k).Nodup := by
  unfold TyL
  rw [List.nodup_cons, List.nodup_flatMap]
  refine ⟨?_, fun n _ => by simp, ?_⟩
  · simp
  · refine List.Pairwise.imp (fun {a b} hab => ?_) List.nodup_range
    simp [Function.onFun, List.disjoint_cons_left, List.disjoint_cons_right]
    omega

/-! ### The structure of a configuration -/

section
variable {S T L : Finset ℕ} {σ : ℕ → ℕ}

/-- The multiplicities of the chain types of a configuration. -/
noncomputable def Mc (S T L : Finset ℕ) (σ : ℕ → ℕ) (t : ℕ × Bool × Bool) : ℕ :=
  if t.1 = 0 then nRole S T L σ loopRole else nRole S T L σ (t.1, t.2.1, t.2.2, 0)

theorem mem_RLc_iff {ρ : Role} : ρ ∈ RLc S T L σ ↔ 0 < nRole S T L σ ρ := by
  unfold RLc nRole
  rw [card_pos, mem_image]
  constructor
  · rintro ⟨e, he, rfl⟩; exact ⟨e, mem_filter.2 ⟨he, rfl⟩⟩
  · rintro ⟨e, he⟩; exact ⟨e, (mem_filter.1 he).1, (mem_filter.1 he).2⟩

theorem nRole_eq_zero {ρ : Role} (h : ∀ e ∈ L, role S T L σ e ≠ ρ) : nRole S T L σ ρ = 0 := by
  unfold nRole
  rw [card_eq_zero, filter_eq_empty_iff]
  exact fun e he => h e he

theorem nRole_shift (hσ : Set.BijOn σ (S : Set ℕ) (T : Set ℕ)) (hch : ChainType S T σ)
    (n : ℕ) (a b : Bool) : ∀ i < n, nRole S T L σ (n, a, b, i) = nRole S T L σ (n, a, b, 0) := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    have hn : rHasNext (n, a, b, i) = true := by
      simp only [rHasNext, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]; omega
    rw [← ih (by omega), ← nRole_next hσ hch hn]
    rfl

theorem role_size (hσ : Set.BijOn σ (S : Set ℕ) (T : Set ℕ)) (hch : ChainType S T σ) {e : ℕ}
    (he : e ∈ L) (h : ¬ (e ∈ S ∧ σ e = e)) :
    (anc S L σ e).card + (desc S L σ e).card + 1 ≤ L.card := by
  have hdis : Disjoint (anc S L σ e) (desc S L σ e) := by
    rw [disjoint_left]
    intro x hx hx'
    simp only [anc, desc, mem_filter] at hx hx'
    exact inn_acyclic hσ.mapsTo hch (hx.2.trans hx'.2)
  have hsub : insert e (anc S L σ e ∪ desc S L σ e) ⊆ L := by
    intro x hx
    simp only [mem_insert, mem_union, anc, desc, mem_filter] at hx
    rcases hx with rfl | h | h
    · exact he
    · exact h.1
    · exact h.1
  have hne : e ∉ anc S L σ e ∪ desc S L σ e := by
    rw [mem_union, not_or]
    exact ⟨not_mem_anc hσ.mapsTo hch e, not_mem_desc hσ.mapsTo hch e⟩
  have := card_le_card hsub
  rw [card_insert_of_notMem hne, card_union_of_disjoint hdis] at this
  exact this

/-- **The role table of a configuration is that of its structure.** -/
theorem nRole_eq_Nst (hσ : Set.BijOn σ (S : Set ℕ) (T : Set ℕ)) (hch : ChainType S T σ)
    {k : ℕ} (hL : L.card = k) (ρ : Role) :
    nRole S T L σ ρ = Nst (stOf (TyL k) (Mc S T L σ)) ρ := by
  unfold Nst
  rw [multOf_stOf (TyL_nodup k), multOf_stOf (TyL_nodup k)]
  obtain ⟨n, a, b, i⟩ := ρ
  simp only
  by_cases h0 : n = 0
  · subst h0
    by_cases hl : ((0, a, b, i) : Role) = loopRole
    · rw [ite_eq_left rfl, ite_eq_left hl, ite_eq_left (mem_TyL.2 (Or.inl rfl)), Mc,
        ite_eq_left rfl, hl]
    · rw [ite_eq_left rfl, ite_eq_right hl]
      refine nRole_eq_zero fun e he h => hl ?_
      have : (role S T L σ e).1 = 0 := by rw [h]
      rw [← h, role_loop (role_fst_eq_zero.1 this)]; rfl
  · rw [ite_eq_right h0]
    by_cases hi : i < n
    · rw [ite_eq_left hi]
      by_cases hk : n ≤ k
      · rw [ite_eq_left (mem_TyL.2 (Or.inr ⟨by omega, hk⟩)), Mc, ite_eq_right h0]
        exact nRole_shift hσ hch n a b i hi
      · rw [ite_eq_right (fun h => by rcases mem_TyL.1 h with h | h <;> simp_all <;> omega)]
        refine nRole_eq_zero fun e he h => ?_
        have hnl : ¬ (e ∈ S ∧ σ e = e) := fun hl => h0 (by rw [role_loop hl] at h; simp at h; omega)
        have := role_size hσ hch he hnl
        rw [role_nonloop hnl] at h
        simp only [Prod.mk.injEq] at h
        omega
    · rw [ite_eq_right hi]
      refine nRole_eq_zero fun e he h => ?_
      have hnl : ¬ (e ∈ S ∧ σ e = e) := fun hl => h0 (by rw [role_loop hl] at h; simp at h; omega)
      rw [role_nonloop hnl] at h
      simp only [Prod.mk.injEq] at h
      omega

theorem RLc_eq_Est (hσ : Set.BijOn σ (S : Set ℕ) (T : Set ℕ)) (hch : ChainType S T σ)
    {k : ℕ} (hL : L.card = k) : RLc S T L σ = Est (stOf (TyL k) (Mc S T L σ)) := by
  ext ρ
  rw [mem_RLc_iff, Est, List.mem_toFinset, mem_roleList_iff (TyL_nodup k) (TyL_ok k),
    nRole_eq_Nst hσ hch hL]

/-- **Every configuration has a structure in the enumeration.** -/
theorem exists_genF (hσ : Set.BijOn σ (S : Set ℕ) (T : Set ℕ)) (hch : ChainType S T σ)
    {k : ℕ} (hS : S.card = k) (hT : T.card = k) (hL : L.card = k) :
    ∃ st ∈ genF k, RLc S T L σ = Est st ∧ ∀ ρ, nRole S T L σ ρ = Nst st ρ := by
  have hE := RLc_eq_Est hσ hch hL
  have hN := nRole_eq_Nst hσ hch hL
  refine ⟨_, ?_, hE, hN⟩
  unfold genF
  rw [List.mem_filter]
  refine ⟨stOf_mem_gen _ _ _ ?_, ?_⟩
  · rw [← sum_rolesOf (TyL_nodup k) (TyL_ok k), ← hE]
    simp only [← hN]
    rw [← hL, card_eq_sum_card_image (role S T L σ) L]
    rfl
  · have h1 := So_add hE hN hS
    have h2 := nIn_eq hσ hE hN
    have h3 := nIn_le (S := S) (L := L) (σ := σ)
    simp only [decide_eq_true_eq]
    omega

end

end Outerplanar.Wecc
