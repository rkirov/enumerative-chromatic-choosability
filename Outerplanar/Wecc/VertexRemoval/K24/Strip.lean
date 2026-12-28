/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.VertexRemoval.K24.Sets

/-!
# Pieces with two outer neighbours

`Stuck G` collects what we use of a 2-connected graph without a removable vertex. `DP G S a p`: the
piece `S` links its outer neighbours `a` and `p` twice in parallel.

* `strip`: in a stuck graph, a connected piece with exactly two outer neighbours `a`, `p` is a
  single vertex, or it links `a` and `p` twice in parallel.

See `Outerplanar/Wecc/VertexRemoval.md`, §6. Formalized by Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc.VertexRemoval.K24

open Finset Relation Outerplanar.Wecc.Dichotomy

variable {V : Type} [Fintype V] {G : SimpleGraph V}

theorem mem_nb {z v : V} : v ∈ nbd G {z} ↔ G.Adj z v := by
  rw [mem_nbd]
  constructor
  · rintro ⟨-, y, hy, h⟩
    rwa [mem_singleton.mp hy] at h
  · exact fun h => ⟨fun e => h.ne' (mem_singleton.mp e), z, mem_singleton_self z, h⟩

/-- The properties of a 2-connected graph without removable vertices. -/
structure Stuck (G : SimpleGraph V) : Prop where
  two : ∀ S : Finset V, S.Nonempty → (∃ v, v ∉ S ∧ v ∉ nbd G S) → 2 ≤ (nbd G S).card
  fact : ∀ z, (nbd G {z}).card ≤ 3 →
    (∃ u v, G.Adj z u ∧ G.Adj z v ∧ u ≠ v ∧ ¬ G.Adj u v ∧ 4 ≤ (nbd G {u}).card ∧
      4 ≤ (nbd G {v}).card) ∨
    ((nbd G {z}).card = 3 ∧ ∀ u v, G.Adj z u → G.Adj z v → ¬ G.Adj u v)

/-- An induction along a connected set. -/
theorem Conn.induct {K : Finset V} (hK : Conn G K) {P : V → Prop} {x : V} (hx : x ∈ K) (hP : P x)
    (h : ∀ a ∈ K, ∀ b ∈ K, G.Adj a b → P a → P b) : ∀ y ∈ K, P y := by
  intro y hy
  have := hK.2 x (mem_coe.mpr hx) y (mem_coe.mpr hy)
  clear hy
  induction this with
  | refl => exact hP
  | @tail b c hab hs ih =>
    exact h _ (mem_coe.mp (mem_of_reflTransGen hab (mem_coe.mpr hx))) _ (mem_coe.mp hs.2) hs.1 ih

variable [DecidableEq V]

/-- `S` links its outer neighbours `a` and `p` twice in parallel. -/
def DP (G : SimpleGraph V) (S : Finset V) (a p : V) : Prop :=
  ∃ A P L M, Dbl G A P L M ∧ a ∈ A ∧ p ∈ P ∧ A ⊆ insert a S ∧ P ⊆ insert p S ∧ L ⊆ S ∧ M ⊆ S

theorem DP.symm {S : Finset V} {a p : V} (h : DP G S a p) : DP G S p a := by
  obtain ⟨A, P, L, M, h, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨P, A, L, M, h.symm, h2, h1, h4, h3, h5, h6⟩

theorem disj_of_sub {A B A' B' : Finset V} (h : Disjoint A' B') (hA : A ⊆ A') (hB : B ⊆ B') :
    Disjoint A B := disjoint_of_subset_left hA (disjoint_of_subset_right hB h)

theorem disj_insert {A B : Finset V} {a b : V} (h : Disjoint A B) (hab : a ≠ b) (ha : a ∉ B)
    (hb : b ∉ A) : Disjoint (insert a A) (insert b B) := by
  rw [disjoint_insert_left, disjoint_insert_right, mem_insert, not_or]
  exact ⟨⟨hab, ha⟩, hb, h⟩

section StripStep

variable {S : Finset V} {a p q : V}

/-- The situation at a vertex `q` that separates `a` from `p` in the piece `S`. -/
structure Mid (G : SimpleGraph V) (S : Finset V) (a p q : V) : Prop where
  cS : Conn G S
  ne : a ≠ p
  nb : nbd G S = {a, p}
  hq : q ∈ S
  sep : ∀ K ⊆ S.erase q, Conn G K → ¬ (a ∈ nbd G K ∧ p ∈ nbd G K)

theorem Mid.symm (h : Mid G S a p q) : Mid G S p a q :=
  ⟨h.cS, h.ne.symm, by rw [h.nb, pair_comm], h.hq, fun K hK cK hh => h.sep K hK cK hh.symm⟩

theorem Mid.a_mem (h : Mid G S a p q) : a ∈ nbd G S := by rw [h.nb]; simp

theorem Mid.a_not (h : Mid G S a p q) : a ∉ S := notMem_of_mem_nbd h.a_mem

theorem Mid.nbd_cpt (h : Mid G S a p q) {k z : V} (hk : k ∈ S.erase q)
    (hz : z ∈ nbd G (cpt G (S.erase q) k)) : z = q ∨ z = a ∨ z = p := by
  have h1 := notMem_of_mem_nbd_cpt hz
  obtain ⟨-, y, hy, hyz⟩ := mem_nbd.mp hz
  by_cases hzS : z ∈ S
  · left
    by_contra hne
    exact h1 (mem_erase.mpr ⟨hne, hzS⟩)
  · right
    have : z ∈ nbd G S := mem_nbd.mpr ⟨hzS, y, mem_of_mem_erase (cpt_subset hk hy), hyz⟩
    rw [h.nb] at this
    simpa using this

theorem Mid.nbd_eq (hs : Stuck G) (h : Mid G S a p q) {k : V} (hk : k ∈ S.erase q)
    (ha : a ∈ nbd G (cpt G (S.erase q) k)) : nbd G (cpt G (S.erase q) k) = {a, q} := by
  have hp : p ∉ nbd G (cpt G (S.erase q) k) := fun hp =>
    h.sep _ (cpt_subset hk) (conn_cpt _ _) ⟨ha, hp⟩
  refine eq_of_subset_of_card_le (fun z hz => ?_) ?_
  · rcases h.nbd_cpt hk hz with rfl | rfl | rfl
    · simp
    · simp
    · exact absurd hz hp
  · refine card_le_two.trans (hs.two _ (conn_cpt _ _).1 ⟨p, fun hpK => ?_, hp⟩)
    exact h.symm.a_not (mem_of_mem_erase (cpt_subset hk hpK))

/-- The connection from `q` to `p`. -/
theorem Mid.exists_link (hs : Stuck G) (h : Mid G S a p q) : ∃ R, Conn G R ∧ q ∈ R ∧ p ∈ R ∧
    R ⊆ insert p S ∧ ∀ k ∈ S.erase q, a ∈ nbd G (cpt G (S.erase q) k) →
      Disjoint R (cpt G (S.erase q) k) := by
  obtain ⟨-, u, hu, hup⟩ := mem_nbd.mp h.symm.a_mem
  have hpS := h.symm.a_not
  by_cases huq : u = q
  · subst huq
    refine ⟨{u, p}, conn_pair hup, by simp, by simp, ?_, fun k hk _ => ?_⟩
    · intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact mem_insert_of_mem hu
      · exact mem_insert.mpr (Or.inl (mem_singleton.mp hz))
    · rw [disjoint_left]
      intro z hz hz'
      have hz' := cpt_subset hk hz'
      rcases mem_insert.mp hz with rfl | hz
      · exact notMem_erase _ _ hz'
      · rw [mem_singleton.mp hz] at hz'
        exact hpS (mem_of_mem_erase hz')
  · have hu' : u ∈ S.erase q := mem_erase.mpr ⟨huq, hu⟩
    have hKS : cpt G (S.erase q) u ⊆ S := (cpt_subset hu').trans (erase_subset _ _)
    have hpK : p ∈ nbd G (cpt G (S.erase q) u) :=
      mem_nbd.mpr ⟨fun h' => hpS (hKS h'), u, mem_cpt_self _ _, hup⟩
    have he := h.symm.nbd_eq hs hu' hpK
    have hqK : q ∈ nbd G (cpt G (S.erase q) u) := by rw [he]; simp
    have c1 : Conn G ({q} ∪ cpt G (S.erase q) u) :=
      (conn_singleton G q).union (conn_cpt _ _) (tch_of_mem_nbd hqK)
    have c2 : Conn G ({p} ∪ ({q} ∪ cpt G (S.erase q) u)) :=
      (conn_singleton G p).union c1 ((tch_of_mem_nbd hpK).mono subset_rfl subset_union_right)
    refine ⟨_, c2, by simp, by simp, ?_, fun k hk hak => ?_⟩
    · intro z hz
      simp only [mem_union, mem_singleton] at hz
      rcases hz with rfl | rfl | hz
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem h.hq
      · exact mem_insert_of_mem (hKS hz)
    · rw [disjoint_left]
      intro z hz hz'
      have hz'' := cpt_subset hk hz'
      simp only [mem_union, mem_singleton] at hz
      rcases hz with rfl | rfl | hz
      · exact hpS (mem_of_mem_erase hz'')
      · exact notMem_erase _ _ hz''
      · rw [← cpt_eq_of_mem hu' hk hz hz', he] at hak
        simp only [mem_insert, mem_singleton] at hak
        rcases hak with hak | hak
        · exact h.ne hak
        · exact h.a_not (hak ▸ h.hq)

/-- The pieces between `a` and `q`: there is at most one, and it is a single vertex. -/
theorem Mid.piece (hs : Stuck G) (h : Mid G S a p q) (hD : ¬ DP G S a p)
    (ih : ∀ K, K.card < S.card → ∀ a p, Conn G K → a ≠ p → nbd G K = {a, p} →
      DP G K a p ∨ ∃ z, K = {z}) {k : V} (hk : k ∈ S.erase q)
    (hak : a ∈ nbd G (cpt G (S.erase q) k)) :
    cpt G (S.erase q) k = {k} ∧ ¬ G.Adj q a ∧ 4 ≤ (nbd G {q}).card ∧
      ∀ k' ∈ S.erase q, a ∈ nbd G (cpt G (S.erase q) k') → k' = k := by
  obtain ⟨R, cR, hqR, hpR, hRS, hRd⟩ := h.exists_link hs
  have haS := h.a_not
  have haR : a ∉ R := fun h' => (mem_insert.mp (hRS h')).elim h.ne haS
  have hKS : ∀ k ∈ S.erase q, cpt G (S.erase q) k ⊆ S := fun k hk =>
    (cpt_subset hk).trans (erase_subset _ _)
  have htq : ∀ k ∈ S.erase q, a ∈ nbd G (cpt G (S.erase q) k) →
      Tch G R (cpt G (S.erase q) k) := fun k hk hak => by
    have : q ∈ nbd G (cpt G (S.erase q) k) := by rw [h.nbd_eq hs hk hak]; simp
    exact (tch_of_mem_nbd this).mono (singleton_subset_iff.mpr hqR) subset_rfl
  have hu : ∀ k' ∈ S.erase q, a ∈ nbd G (cpt G (S.erase q) k') →
      cpt G (S.erase q) k' = cpt G (S.erase q) k := by
    intro k' hk' hak'
    by_contra hne
    refine hD ⟨{a}, R, _, _, ⟨conn_singleton G a, cR, conn_cpt (S.erase q) k',
      conn_cpt (S.erase q) k, ?_, ?_, ?_, hRd k' hk' hak', hRd k hk hak, ?_, tch_of_mem_nbd hak',
      tch_of_mem_nbd hak, htq k' hk' hak', htq k hk hak⟩, mem_singleton_self a, hpR, by simp, hRS,
      hKS k' hk', hKS k hk⟩
    · exact disjoint_singleton_left.mpr haR
    · exact disjoint_singleton_left.mpr (notMem_of_mem_nbd hak')
    · exact disjoint_singleton_left.mpr (notMem_of_mem_nbd hak)
    · rw [disjoint_left]
      exact fun z hz hz' => hne (cpt_eq_of_mem hk' hk hz hz')
  have hlt : (cpt G (S.erase q) k).card < S.card :=
    (card_le_card (cpt_subset hk)).trans_lt (card_erase_lt_of_mem h.hq)
  have haq : a ≠ q := fun e => haS (e ▸ h.hq)
  have hone : ∃ z, cpt G (S.erase q) k = {z} := by
    refine (ih _ hlt a q (conn_cpt _ _) haq (h.nbd_eq hs hk hak)).resolve_left ?_
    rintro ⟨A, P, L, M, hdb, haA, hqP, hA, hP, hL, hM⟩
    have hAR : Disjoint A R := by
      refine disj_of_sub ?_ hA subset_rfl
      rw [disjoint_insert_left]
      exact ⟨haR, (hRd k hk hak).symm⟩
    refine hD ⟨A, P ∪ R, L, M, hdb.mono subset_rfl subset_union_left hdb.cA
      (hdb.cP.union_of_mem cR hqP hqR) (disjoint_union_right.mpr ⟨hdb.dAP, hAR⟩) hdb.dAL hdb.dAM
      (disjoint_union_left.mpr ⟨hdb.dPL, disj_of_sub (hRd k hk hak) subset_rfl hL⟩)
      (disjoint_union_left.mpr ⟨hdb.dPM, disj_of_sub (hRd k hk hak) subset_rfl hM⟩), haA,
      mem_union_right _ hpR, hA.trans (insert_subset_insert _ (hKS k hk)), ?_,
      hL.trans (hKS k hk), hM.trans (hKS k hk)⟩
    refine union_subset (hP.trans ?_) hRS
    exact insert_subset (mem_insert_of_mem h.hq) ((hKS k hk).trans (subset_insert _ _))
  obtain ⟨z, hz⟩ := hone
  have hkz : k = z := mem_singleton.mp (hz ▸ mem_cpt_self (S.erase q) k)
  subst hkz
  have hN := h.nbd_eq hs hk hak
  rw [hz] at hN
  have hc : (nbd G {k}).card ≤ 2 := by rw [hN]; exact card_le_two
  have hN' : ∀ u, G.Adj k u → u = a ∨ u = q := fun u hu => by
    have := mem_nb.mpr hu
    rw [hN] at this
    simpa using this
  refine ⟨hz, ?_⟩
  rcases hs.fact k (by omega) with ⟨u, v, hku, hkv, huv, hna, h4, h4'⟩ | ⟨h3, -⟩
  · refine ⟨?_, ?_, fun k' hk' hak' => ?_⟩
    · rcases hN' u hku with rfl | rfl <;> rcases hN' v hkv with rfl | rfl
      · exact absurd rfl huv
      · exact fun e => hna e.symm
      · exact hna
      · exact absurd rfl huv
    · rcases hN' u hku with rfl | rfl <;> rcases hN' v hkv with rfl | rfl
      · exact absurd rfl huv
      · exact h4'
      · exact h4
      · exact absurd rfl huv
    · have := hu k' hk' hak'
      rw [hz] at this
      exact mem_singleton.mp (this ▸ mem_cpt_self (S.erase q) k')
  · omega

theorem Mid.contra (hs : Stuck G) (h : Mid G S a p q) (hD : ¬ DP G S a p)
    (ih : ∀ K, K.card < S.card → ∀ a p, Conn G K → a ≠ p → nbd G K = {a, p} →
      DP G K a p ∨ ∃ z, K = {z}) {k : V} (hk : k ∈ S.erase q)
    (hak : a ∈ nbd G (cpt G (S.erase q) k)) : False := by
  obtain ⟨-, hqa, hq4, hu⟩ := h.piece hs hD ih hk hak
  have hty : ∀ w ∈ S.erase q, a ∈ nbd G (cpt G (S.erase q) w) ∨
      p ∈ nbd G (cpt G (S.erase q) w) := by
    intro w hw
    by_contra hno
    rw [not_or] at hno
    have : (nbd G (cpt G (S.erase q) w)).card ≤ 1 := by
      refine card_le_one.mpr fun x hx y hy => ?_
      have hh : ∀ x ∈ nbd G (cpt G (S.erase q) w), x = q := fun x hx => by
        rcases h.nbd_cpt hw hx with rfl | rfl | rfl
        · rfl
        · exact absurd hx hno.1
        · exact absurd hx hno.2
      rw [hh x hx, hh y hy]
    have := hs.two _ (conn_cpt (S.erase q) w).1
      ⟨a, fun h' => h.a_not (mem_of_mem_erase (cpt_subset hw h')), hno.1⟩
    omega
  have hD' : ¬ DP G S p a := fun h' => hD h'.symm
  have hNq : ∀ w ∈ nbd G {q}, w ∈ S.erase q ∨ w = p := by
    intro w hw
    have hw := mem_nb.mp hw
    by_cases hwS : w ∈ S
    · exact Or.inl (mem_erase.mpr ⟨hw.ne', hwS⟩)
    · have : w ∈ nbd G S := mem_nbd.mpr ⟨hwS, q, h.hq, hw⟩
      rw [h.nb] at this
      simp only [mem_insert, mem_singleton] at this
      exact Or.inr (this.resolve_left fun e => hqa (e ▸ hw))
  by_cases h2 : ∃ k₂ ∈ S.erase q, p ∈ nbd G (cpt G (S.erase q) k₂)
  · obtain ⟨k₂, hk₂, hpk⟩ := h2
    obtain ⟨-, -, -, hu₂⟩ := h.symm.piece hs hD' ih hk₂ hpk
    have : nbd G {q} ⊆ {k, k₂, p} := by
      intro w hw
      simp only [mem_insert, mem_singleton]
      rcases hNq w hw with hw | rfl
      · rcases hty w hw with h' | h'
        · exact Or.inl (hu w hw h')
        · exact Or.inr (Or.inl (hu₂ w hw h'))
      · exact Or.inr (Or.inr rfl)
    have := (card_le_card this).trans card_le_three
    omega
  · have : nbd G {q} ⊆ {k, p} := by
      intro w hw
      simp only [mem_insert, mem_singleton]
      rcases hNq w hw with hw | rfl
      · exact Or.inl (hu w hw ((hty w hw).resolve_right fun h' => h2 ⟨w, hw, h'⟩))
      · exact Or.inr rfl
    have := (card_le_card this).trans card_le_two
    omega

end StripStep

/-- **Pieces with two outer neighbours.** -/
theorem strip (hs : Stuck G) : ∀ (S : Finset V) (a p : V), Conn G S → a ≠ p →
    nbd G S = {a, p} → DP G S a p ∨ ∃ z, S = {z} := by
  intro S
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
  subst hn
  intro a p cS hap hN
  by_contra hno
  rw [not_or] at hno
  obtain ⟨hD, hone⟩ := hno
  have haN : a ∈ nbd G S := by rw [hN]; simp
  have hpN : p ∈ nbd G S := by rw [hN]; simp
  have haS := notMem_of_mem_nbd haN
  have hpS := notMem_of_mem_nbd hpN
  have ih' : ∀ K : Finset V, K.card < S.card → ∀ a p, Conn G K → a ≠ p → nbd G K = {a, p} →
      DP G K a p ∨ ∃ z, K = {z} := fun K hK a p => ih _ hK K rfl a p
  let H := restrict G {z | z ∈ S}
  by_cases h : ∀ X, Cut H (nbd G {a} ∩ S) (nbd G {p} ∩ S) X → 2 ≤ X.card
  · obtain ⟨C, dC, hC⟩ := menger 2 H _ _ h
    have hin : ∀ i, fs (C i) ⊆ S := fun i => by
      obtain ⟨cc, ⟨a, ha, haC⟩, -⟩ := hC i
      intro z hz
      exact conn_subset cc haC (P := fun z => z ∈ S) (mem_inter.mp ha).2 (fun p q hpq _ => hpq.2.2)
        z (mem_fs.mp hz)
    have cc : ∀ i, Conn G (fs (C i)) := fun i =>
      conn_fs (isConn_mono (restrict_le _ _) (hC i).1) ⟨_, (hC i).2.1.choose_spec.2⟩
    have ta : ∀ i, Tch G {a} (fs (C i)) := fun i => by
      obtain ⟨-, ⟨u, hu, huC⟩, -⟩ := hC i
      exact ⟨a, mem_singleton_self a, u, mem_fs.mpr huC, mem_nb.mp (mem_inter.mp hu).1⟩
    have tp : ∀ i, Tch G {p} (fs (C i)) := fun i => by
      obtain ⟨-, -, ⟨u, hu, huC⟩⟩ := hC i
      exact ⟨p, mem_singleton_self p, u, mem_fs.mpr huC, mem_nb.mp (mem_inter.mp hu).1⟩
    refine hD ⟨{a}, {p}, fs (C 0), fs (C 1), ⟨conn_singleton G a, conn_singleton G p, cc 0, cc 1,
      disjoint_singleton.mpr hap, disjoint_singleton_left.mpr fun h => haS (hin 0 h),
      disjoint_singleton_left.mpr fun h => haS (hin 1 h),
      disjoint_singleton_left.mpr fun h => hpS (hin 0 h),
      disjoint_singleton_left.mpr fun h => hpS (hin 1 h), ?_, ta 0, ta 1, tp 0, tp 1⟩,
      mem_singleton_self a, mem_singleton_self p, by simp, by simp, hin 0, hin 1⟩
    rw [disjoint_left]
    exact fun z hz hz' => Set.disjoint_left.mp (dC 0 1 (by decide)) (mem_fs.mp hz) (mem_fs.mp hz')
  push Not at h
  obtain ⟨X, ⟨L, hLX, hA, hB, hL⟩, hX⟩ := h
  have key : ∀ K ⊆ S, Conn G K → Disjoint K X → ¬ (a ∈ nbd G K ∧ p ∈ nbd G K) := by
    rintro K hK cK hKX ⟨ha, hp⟩
    obtain ⟨-, u, hu, hua⟩ := mem_nbd.mp ha
    obtain ⟨-, v, hv, hvp⟩ := mem_nbd.mp hp
    have huL : u ∈ L := (hA u (mem_inter.mpr ⟨mem_nb.mpr hua.symm, hK hu⟩)).resolve_right
      fun h => disjoint_left.mp hKX hu h
    have := cK.induct hu huL fun x hx y hy hxy hxL =>
      (hL x hxL y ⟨hxy, hK hx, hK hy⟩).resolve_right fun h => disjoint_left.mp hKX hy h
    exact hB v (this v hv) (mem_inter.mpr ⟨mem_nb.mpr hvp.symm, hK hv⟩)
  have : ∃ q ∈ S, q ∈ X := by
    by_contra hno
    push Not at hno
    exact key S subset_rfl cS (disjoint_left.mpr hno) ⟨haN, hpN⟩
  obtain ⟨q, hq, hqX⟩ := this
  have hXq : ∀ x ∈ X, x = q := fun x hx => card_le_one.mp (by omega) x hx q hqX
  have hmid : Mid G S a p q := ⟨cS, hap, hN, hq, fun K hK cK => key K (hK.trans (erase_subset _ _)) cK
    (disjoint_left.mpr fun z hz hz' => by
      have := hK hz
      rw [hXq z hz'] at this
      exact notMem_erase _ _ this)⟩
  have : ∃ k, k ∈ S.erase q := by
    by_contra hno
    push Not at hno
    refine hone ⟨q, eq_singleton_iff_unique_mem.mpr ⟨hq, fun x hx => ?_⟩⟩
    by_contra hne
    exact hno x (mem_erase.mpr ⟨hne, hx⟩)
  obtain ⟨k, hk⟩ := this
  by_cases h1 : a ∈ nbd G (cpt G (S.erase q) k)
  · exact hmid.contra hs hD ih' hk h1
  by_cases h2 : p ∈ nbd G (cpt G (S.erase q) k)
  · exact hmid.symm.contra hs (fun h' => hD h'.symm) ih' hk h2
  have h3 := hs.two _ (conn_cpt (S.erase q) k).1
    ⟨a, fun h' => haS (mem_of_mem_erase (cpt_subset hk h')), h1⟩
  have h4 : (nbd G (cpt G (S.erase q) k)).card ≤ 1 := by
    have hh : ∀ x ∈ nbd G (cpt G (S.erase q) k), x = q := fun x hx => by
      rcases hmid.nbd_cpt hk hx with rfl | rfl | rfl
      · rfl
      · exact absurd hx h1
      · exact absurd hx h2
    exact card_le_one.mpr fun x hx y hy => by rw [hh x hx, hh y hy]
  omega

end Outerplanar.Wecc.VertexRemoval.K24
