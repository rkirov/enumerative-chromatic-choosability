/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.Dichotomy.Decomp.Basic
import Outerplanar.Wecc.Dichotomy.Top.Menger

/-!
# Connected sets, double links and full separations in graphs without a `K₂,₄` minor

* `Conn`, `Tch`: nonempty connected sets; two sets joined by an edge;
* `four`: two poles and four connected sets touching both give a `K₂,₄` minor;
* `Dbl A P L M`: poles `A`, `P` and two connected sets `L`, `M` touching both; two such pairs with
  the same poles give the minor (`Dbl.false`);
* `Full S F`: two connected sets with the same neighbourhood of at most three vertices;
* `full_of_sep`: **two disjoint connected sets without an edge between them lie on the two sides of
  such a separation**, by Menger's theorem;
* `exists_minimal`: a minimal side `S` with a connected set `W ⊆ S` that has at least four
  neighbours; then all vertices of the separator are neighbours of every such `W`.

See `Outerplanar/Wecc/VertexRemoval.md`, §6. Formalized by Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar.Wecc.VertexRemoval.K24

open Finset Relation Outerplanar.Wecc.Dichotomy

variable {V : Type} [Fintype V] {G : SimpleGraph V}

/-- A nonempty connected set. -/
def Conn (G : SimpleGraph V) (S : Finset V) : Prop := S.Nonempty ∧ IsConn G (S : Set V)

/-- An edge joins the two sets. -/
def Tch (G : SimpleGraph V) (P Q : Finset V) : Prop := ∃ x ∈ P, ∃ y ∈ Q, G.Adj x y

/-- No `K₂,₄` minor. -/
abbrev Free (G : SimpleGraph V) : Prop :=
  ¬ IsMinor (completeBipartiteGraph (Fin 2) (Fin 4)) G

theorem Tch.symm {P Q : Finset V} (h : Tch G P Q) : Tch G Q P := by
  obtain ⟨x, hx, y, hy, h⟩ := h
  exact ⟨y, hy, x, hx, h.symm⟩

theorem Tch.mono {P Q P' Q' : Finset V} (h : Tch G P Q) (hP : P ⊆ P') (hQ : Q ⊆ Q') :
    Tch G P' Q' := by
  obtain ⟨x, hx, y, hy, h⟩ := h
  exact ⟨x, hP hx, y, hQ hy, h⟩

theorem conn_singleton (G : SimpleGraph V) (a : V) : Conn G {a} :=
  ⟨singleton_nonempty a, by rw [coe_singleton]; exact isConn_singleton G a⟩

section

variable [DecidableEq V]

theorem Conn.union {P Q : Finset V} (hP : Conn G P) (hQ : Conn G Q) (h : Tch G P Q) :
    Conn G (P ∪ Q) := by
  obtain ⟨x, hx, y, hy, h⟩ := h
  refine ⟨hP.1.mono subset_union_left, ?_⟩
  rw [coe_union]
  exact isConn_union hP.2 hQ.2 (mem_coe.mpr hx) (mem_coe.mpr hy) h

theorem Conn.union_of_mem {P Q : Finset V} (hP : Conn G P) (hQ : Conn G Q) {x : V} (hx : x ∈ P)
    (hy : x ∈ Q) : Conn G (P ∪ Q) := by
  refine ⟨hP.1.mono subset_union_left, ?_⟩
  rw [coe_union]
  exact isConn_union_of_mem hP.2 hQ.2 (mem_coe.mpr hx) (mem_coe.mpr hy)

theorem conn_pair {a b : V} (h : G.Adj a b) : Conn G {a, b} :=
  (conn_singleton G a).union (conn_singleton G b)
    ⟨a, mem_singleton_self a, b, mem_singleton_self b, h⟩

/-- Two poles and four connected sets touching both. -/
theorem four (hG : Free G) {P Q : Finset V} (C : Fin 4 → Finset V) (cP : Conn G P) (cQ : Conn G Q)
    (hPQ : Disjoint P Q) (hC : ∀ i, Conn G (C i)) (hd : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (dP : ∀ i, Disjoint P (C i)) (dQ : ∀ i, Disjoint Q (C i)) (tP : ∀ i, Tch G P (C i))
    (tQ : ∀ i, Tch G Q (C i)) : False := by
  have hinj : Function.Injective C := fun i j e => by
    by_contra hne
    obtain ⟨x, hx⟩ := (hC i).1
    exact disjoint_left.mp (hd i j hne) hx (e ▸ hx)
  have key : ∀ K ∈ univ.image C, ∃ i, C i = K := fun K hK => by
    obtain ⟨i, -, h⟩ := mem_image.mp hK
    exact ⟨i, h⟩
  refine hG (isMinor_K2t (P := (P : Set V)) (Q := (Q : Set V)) (𝒦 := univ.image C)
    (by exact_mod_cast cP.1) (by exact_mod_cast cQ.1) cP.2 cQ.2
    (fun x hx hx' => disjoint_left.mp hPQ (mem_coe.mp hx) (mem_coe.mp hx')) ?_ ?_ ?_ ?_ ?_ ?_)
  · intro K hK L hL x hx hx'
    obtain ⟨i, rfl⟩ := key K hK
    obtain ⟨j, rfl⟩ := key L hL
    by_contra hne
    exact disjoint_left.mp (hd i j fun e => hne (e ▸ rfl)) hx hx'
  · intro K hK
    obtain ⟨i, rfl⟩ := key K hK
    exact (hC i).2
  · intro K hK x hx
    obtain ⟨i, rfl⟩ := key K hK
    exact ⟨fun h => disjoint_left.mp (dP i) (mem_coe.mp h) hx,
      fun h => disjoint_left.mp (dQ i) (mem_coe.mp h) hx⟩
  · intro K hK
    obtain ⟨i, rfl⟩ := key K hK
    obtain ⟨x, hx, y, hy, h⟩ := tP i
    exact ⟨x, mem_coe.mpr hx, y, hy, h⟩
  · intro K hK
    obtain ⟨i, rfl⟩ := key K hK
    obtain ⟨x, hx, y, hy, h⟩ := tQ i
    exact ⟨x, mem_coe.mpr hx, y, hy, h⟩
  · rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]

/-- Two poles and two connected sets touching both. -/
structure Dbl (G : SimpleGraph V) (A P L M : Finset V) : Prop where
  cA : Conn G A
  cP : Conn G P
  cL : Conn G L
  cM : Conn G M
  dAP : Disjoint A P
  dAL : Disjoint A L
  dAM : Disjoint A M
  dPL : Disjoint P L
  dPM : Disjoint P M
  dLM : Disjoint L M
  tAL : Tch G A L
  tAM : Tch G A M
  tPL : Tch G P L
  tPM : Tch G P M

theorem Dbl.symm {A P L M : Finset V} (h : Dbl G A P L M) : Dbl G P A L M :=
  ⟨h.cP, h.cA, h.cL, h.cM, h.dAP.symm, h.dPL, h.dPM, h.dAL, h.dAM, h.dLM, h.tPL, h.tPM, h.tAL,
    h.tAM⟩

theorem Dbl.mono {A P L M A' P' : Finset V} (h : Dbl G A P L M) (hA : A ⊆ A') (hP : P ⊆ P')
    (cA : Conn G A') (cP : Conn G P') (d : Disjoint A' P') (dAL : Disjoint A' L)
    (dAM : Disjoint A' M) (dPL : Disjoint P' L) (dPM : Disjoint P' M) : Dbl G A' P' L M :=
  ⟨cA, cP, h.cL, h.cM, d, dAL, dAM, dPL, dPM, h.dLM, h.tAL.mono hA subset_rfl,
    h.tAM.mono hA subset_rfl, h.tPL.mono hP subset_rfl, h.tPM.mono hP subset_rfl⟩

theorem Dbl.false (hG : Free G) {A P L M L' M' : Finset V} (h : Dbl G A P L M)
    (h' : Dbl G A P L' M') (d₁ : Disjoint L L') (d₂ : Disjoint L M') (d₃ : Disjoint M L')
    (d₄ : Disjoint M M') : False := by
  refine four hG ![L, M, L', M'] h.cA h.cP h.dAP ?_ ?_ ?_ ?_ ?_ ?_
  · intro i; fin_cases i
    exacts [h.cL, h.cM, h'.cL, h'.cM]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij | exact h.dLM | exact h.dLM.symm | exact h'.dLM | exact h'.dLM.symm
      | exact d₁ | exact d₁.symm | exact d₂ | exact d₂.symm | exact d₃ | exact d₃.symm | exact d₄
      | exact d₄.symm
  · intro i; fin_cases i
    exacts [h.dAL, h.dAM, h'.dAL, h'.dAM]
  · intro i; fin_cases i
    exacts [h.dPL, h.dPM, h'.dPL, h'.dPM]
  · intro i; fin_cases i
    exacts [h.tAL, h.tAM, h'.tAL, h'.tAM]
  · intro i; fin_cases i
    exacts [h.tPL, h.tPM, h'.tPL, h'.tPM]

end

/-! ### Components -/

theorem conn_cpt (U : Finset V) (a : V) : Conn G (cpt G U a) := ⟨⟨a, mem_cpt_self U a⟩, isConn_cpt U a⟩

/-- A connected set in `U` lies in the component of each of its vertices. -/
theorem Conn.subset_cpt {K U : Finset V} (hK : Conn G K) (hKU : K ⊆ U) {a : V} (ha : a ∈ K) :
    K ⊆ cpt G U a := fun z hz =>
  mem_cpt.mpr (reflTransGen_mono (by exact_mod_cast hKU) (hK.2 a (mem_coe.mpr ha) z (mem_coe.mpr hz)))

theorem nbd_cpt_subset {U : Finset V} {a : V} (ha : a ∈ U) : nbd G (cpt G U a) ⊆ nbd G U := by
  intro z hz
  obtain ⟨-, y, hy, h⟩ := mem_nbd.mp hz
  exact mem_nbd.mpr ⟨notMem_of_mem_nbd_cpt hz, y, cpt_subset ha hy, h⟩

theorem tch_of_mem_nbd {S : Finset V} {c : V} (h : c ∈ nbd G S) : Tch G {c} S := by
  obtain ⟨-, y, hy, h⟩ := mem_nbd.mp h
  exact ⟨c, mem_singleton_self c, y, hy, h.symm⟩

/-- `C` as a finite set. -/
noncomputable def fs (C : Set V) : Finset V := by
  classical exact univ.filter fun z => z ∈ C

theorem mem_fs {C : Set V} {z : V} : z ∈ fs C ↔ z ∈ C := by simp [fs]

theorem coe_fs (C : Set V) : (fs C : Set V) = C := by ext z; rw [mem_coe, mem_fs]

theorem conn_fs {C : Set V} (h : IsConn G C) (hn : C.Nonempty) : Conn G (fs C) :=
  ⟨hn.imp fun _ => mem_fs.mpr, by rw [coe_fs]; exact h⟩

/-! ### Full separations -/

variable [DecidableEq V]

/-- Two disjoint connected sets with the same neighbourhood, of at most three vertices. -/
structure Full (G : SimpleGraph V) (S F : Finset V) : Prop where
  cS : Conn G S
  cF : Conn G F
  disj : Disjoint S F
  eq : nbd G S = nbd G F
  le : (nbd G S).card ≤ 3

theorem Full.symm {S F : Finset V} (h : Full G S F) : Full G F S :=
  ⟨h.cF, h.cS, h.disj.symm, h.eq.symm, h.eq ▸ h.le⟩

/-- From a separation to a full one. -/
theorem full_of_closed {W S Y : Finset V} (cW : Conn G W) (cY : Conn G Y) (hWS : W ⊆ S)
    (hSY : Disjoint S Y) (hN : Disjoint (nbd G S) Y) (hc : (nbd G S).card ≤ 3) :
    ∃ S' F, Full G S' F ∧ W ⊆ S' ∧ Y ⊆ F := by
  obtain ⟨w, hw⟩ := cW.1
  obtain ⟨y, hy⟩ := cY.1
  set S₁ := cpt G S w with hS₁
  have hWS₁ : W ⊆ S₁ := cW.subset_cpt hWS hw
  have hS₁S : S₁ ⊆ S := cpt_subset (hWS hw)
  have hN₁ : nbd G S₁ ⊆ nbd G S := nbd_cpt_subset (hWS hw)
  have hYU : Y ⊆ univ \ nbd G S₁ := fun z hz =>
    mem_sdiff.mpr ⟨mem_univ _, fun h => disjoint_left.mp hN (hN₁ h) hz⟩
  set F := cpt G (univ \ nbd G S₁) y with hF
  have hYF : Y ⊆ F := cY.subset_cpt hYU hy
  have hNF : nbd G F ⊆ nbd G S₁ := fun z hz => by
    have := notMem_of_mem_nbd_cpt hz
    simpa using this
  have hyS₁ : y ∉ S₁ := fun h => disjoint_left.mp hSY (hS₁S h) hy
  have hFS₁ : Disjoint S₁ F := by
    rw [disjoint_left]
    intro z hz hz'
    refine hyS₁ (subset_of_conn (conn_cpt _ y).2 (fun u hu => ?_) hz' hz (hYF hy))
    exact (mem_sdiff.mp (cpt_subset (hYU hy) hu)).2
  have hS₁U : S₁ ⊆ univ \ nbd G F := fun z hz =>
    mem_sdiff.mpr ⟨mem_univ _, fun h => notMem_of_mem_nbd (hNF h) hz⟩
  have cS₁ : Conn G S₁ := conn_cpt S w
  have hwS₁ : w ∈ S₁ := hWS₁ hw
  set S' := cpt G (univ \ nbd G F) w with hS'
  have hS₁S' : S₁ ⊆ S' := cS₁.subset_cpt hS₁U hwS₁
  have hNS' : nbd G S' ⊆ nbd G F := fun z hz => by
    have := notMem_of_mem_nbd_cpt hz
    simpa using this
  have hd : Disjoint S' F := by
    rw [disjoint_left]
    intro z hz hz'
    refine disjoint_left.mp hFS₁ hwS₁ (subset_of_conn (conn_cpt _ w).2 (fun u hu => ?_) hz hz'
      (hS₁S' hwS₁))
    exact (mem_sdiff.mp (cpt_subset (hS₁U hwS₁) hu)).2
  have hNe : nbd G S' = nbd G F := by
    refine subset_antisymm hNS' fun z hz => ?_
    obtain ⟨-, s, hs, h⟩ := mem_nbd.mp (hNF hz)
    refine mem_nbd.mpr ⟨fun hzS => ?_, s, hS₁S' hs, h⟩
    exact (mem_sdiff.mp (cpt_subset (hS₁U hwS₁) hzS)).2 hz
  refine ⟨S', F, ⟨conn_cpt _ w, conn_cpt _ y, hd, hNe, ?_⟩, hWS₁.trans hS₁S', hYF⟩
  rw [hNe]
  exact (card_le_card (hNF.trans hN₁)).trans hc

/-- **The separation lemma.** Without a `K₂,₄` minor, two disjoint connected sets with no edge
between them lie on the two sides of a full separation. -/
theorem full_of_sep (hG : Free G) {W Y : Finset V} (cW : Conn G W) (cY : Conn G Y)
    (hWY : Disjoint W Y) (hn : ¬ Tch G W Y) : ∃ S F, Full G S F ∧ W ⊆ S ∧ Y ⊆ F := by
  let H := restrict G {z | z ∉ W ∧ z ∉ Y}
  have hWN : ∀ a ∈ nbd G W, a ∉ W ∧ a ∉ Y := fun a ha => by
    obtain ⟨h1, w, hw, h⟩ := mem_nbd.mp ha
    exact ⟨h1, fun h' => hn ⟨w, hw, a, h', h⟩⟩
  by_cases h : ∀ X, Cut H (nbd G W) (nbd G Y) X → 4 ≤ X.card
  · exfalso
    obtain ⟨C, dC, hC⟩ := menger 4 H _ _ h
    have hin : ∀ i, ∀ z ∈ C i, z ∉ W ∧ z ∉ Y := fun i => by
      obtain ⟨cc, ⟨a, ha, haC⟩, -⟩ := hC i
      exact conn_subset cc haC (hWN a ha) fun p q hpq _ => hpq.2.2
    refine four hG (fun i => fs (C i)) cW cY hWY (fun i => ?_) (fun i j hij => ?_) (fun i => ?_)
      (fun i => ?_) (fun i => ?_) (fun i => ?_)
    · obtain ⟨cc, ⟨a, ha, haC⟩, -⟩ := hC i
      exact conn_fs (isConn_mono (restrict_le _ _) cc) ⟨a, haC⟩
    · rw [disjoint_left]
      exact fun z hz hz' => Set.disjoint_left.mp (dC i j hij) (mem_fs.mp hz) (mem_fs.mp hz')
    · rw [disjoint_left]
      exact fun z hz hz' => (hin i z (mem_fs.mp hz')).1 hz
    · rw [disjoint_left]
      exact fun z hz hz' => (hin i z (mem_fs.mp hz')).2 hz
    · obtain ⟨-, ⟨a, ha, haC⟩, -⟩ := hC i
      obtain ⟨-, w, hw, h⟩ := mem_nbd.mp ha
      exact ⟨w, hw, a, mem_fs.mpr haC, h⟩
    · obtain ⟨-, -, ⟨a, ha, haC⟩⟩ := hC i
      obtain ⟨-, w, hw, h⟩ := mem_nbd.mp ha
      exact ⟨w, hw, a, mem_fs.mpr haC, h⟩
  push Not at h
  obtain ⟨X, ⟨L, hLX, hA, hB, hL⟩, hX⟩ := h
  have hcl : nbd G (W ∪ L \ (W ∪ Y)) ⊆ X \ Y := by
    intro b hb
    obtain ⟨h1, a, ha, hab⟩ := mem_nbd.mp hb
    simp only [mem_union, mem_sdiff, not_or, not_and, not_not] at h1 ha
    obtain ⟨hbW, hbL⟩ := h1
    rcases ha with ha | ⟨haL, haW, haY⟩
    · have hbY : b ∉ Y := fun h => hn ⟨a, ha, b, h, hab⟩
      refine mem_sdiff.mpr ⟨(hA b (mem_nbd.mpr ⟨hbW, a, ha, hab⟩)).resolve_left fun h => ?_, hbY⟩
      exact hbY (hbL h hbW)
    · have hbY : b ∉ Y := fun h => hB a haL (mem_nbd.mpr ⟨haY, b, h, hab.symm⟩)
      refine mem_sdiff.mpr ⟨(hL a haL b ⟨hab, ⟨haW, haY⟩, ⟨hbW, hbY⟩⟩).resolve_left fun h => ?_, hbY⟩
      exact hbY (hbL h hbW)
  refine full_of_closed cW cY subset_union_left ?_ ?_ ((card_le_card hcl).trans ?_)
  · rw [disjoint_left]
    intro z hz hz'
    simp only [mem_union, mem_sdiff, not_or] at hz
    exact hz.elim (fun h => disjoint_left.mp hWY h hz') fun h => h.2.2 hz'
  · rw [disjoint_left]
    exact fun z hz hz' => (mem_sdiff.mp (hcl hz)).2 hz'
  · exact (card_le_card sdiff_subset).trans (by omega)

/-- A connected set with at least four neighbours. -/
def Big (G : SimpleGraph V) (W : Finset V) : Prop := Conn G W ∧ 4 ≤ (nbd G W).card

/-- A full separation with a big set on both sides. -/
def Two (G : SimpleGraph V) (S F : Finset V) : Prop :=
  Full G S F ∧ (∃ W ⊆ S, Big G W) ∧ ∃ W ⊆ F, Big G W

theorem Two.symm {S F : Finset V} (h : Two G S F) : Two G F S := ⟨h.1.symm, h.2.2, h.2.1⟩

/-- **Minimal sides.** Inside `Z` there is a side `S` such that every big set in `S` is adjacent to
the whole separator. -/
theorem exists_minimal (hG : Free G) {S₀ F₀ : Finset V} (h₀ : Two G S₀ F₀) :
    ∃ S F, Two G S F ∧ S ⊆ S₀ ∧ ∀ W ⊆ S, Big G W → nbd G S ⊆ nbd G W := by
  classical
  obtain ⟨S, hS, hmin⟩ := exists_min_image
    (univ.filter fun S : Finset V => S ⊆ S₀ ∧ ∃ F, Two G S F) card
    ⟨S₀, mem_filter.mpr ⟨mem_univ _, subset_rfl, F₀, h₀⟩⟩
  obtain ⟨-, hSZ, F, hF⟩ := mem_filter.mp hS
  refine ⟨S, F, hF, hSZ, fun W hWS bW c hc => ?_⟩
  by_contra hcW
  obtain ⟨hfull, -, W', hW'F, bW'⟩ := hF
  have hcF : c ∈ nbd G F := hfull.eq ▸ hc
  have hcS : c ∉ S := notMem_of_mem_nbd hc
  have cY : Conn G (insert c F) := by
    rw [insert_eq]
    exact (conn_singleton G c).union hfull.cF (tch_of_mem_nbd hcF)
  have hWF : ∀ w ∈ W, ∀ f ∈ F, ¬ G.Adj w f := fun w hw f hf h => by
    have : f ∈ nbd G S := mem_nbd.mpr ⟨fun h' => disjoint_left.mp hfull.disj h' hf, w, hWS hw, h⟩
    exact notMem_of_mem_nbd (hfull.eq ▸ this) hf
  obtain ⟨S', F', hfull', hW, hY⟩ := full_of_sep hG bW.1 cY (by
      rw [disjoint_left]
      intro w hw hw'
      rcases mem_insert.mp hw' with rfl | h
      · exact hcS (hWS hw)
      · exact disjoint_left.mp hfull.disj (hWS hw) h) (by
      rintro ⟨w, hw, f, hf, h⟩
      rcases mem_insert.mp hf with rfl | hf
      · exact hcW (mem_nbd.mpr ⟨fun h' => hcS (hWS h'), w, hw, h⟩)
      · exact hWF w hw f hf h)
  obtain ⟨w, hw⟩ := bW.1.1
  have hS'S : S' ⊆ S := by
    refine subset_of_conn hfull'.cS.2 (fun z hz hzN => ?_) (hW hw) (hWS hw)
    obtain ⟨-, f, hf, h⟩ := mem_nbd.mp (hfull.eq ▸ hzN : z ∈ nbd G F)
    have hzF' : z ∉ F' := disjoint_left.mp hfull'.disj hz
    have : z ∈ nbd G F' := mem_nbd.mpr ⟨hzF', f, hY (mem_insert_of_mem hf), h⟩
    exact notMem_of_mem_nbd (hfull'.eq ▸ this : z ∈ nbd G S') hz
  have hlt : S'.card < S.card := by
    refine card_lt_card ⟨hS'S, fun hSS' => ?_⟩
    obtain ⟨-, s, hs, h⟩ := mem_nbd.mp hc
    have : c ∈ nbd G S' := mem_nbd.mpr ⟨fun h' => hcS (hS'S h'), s, hSS' hs, h⟩
    exact notMem_of_mem_nbd (hfull'.eq ▸ this : c ∈ nbd G F') (hY (mem_insert_self _ _))
  refine absurd (hmin S' (mem_filter.mpr ⟨mem_univ _, hS'S.trans hSZ, F', hfull', ⟨W, hW, bW⟩, W',
    hW'F.trans ((subset_insert _ _).trans hY), bW'⟩)) (by omega)

end Outerplanar.Wecc.VertexRemoval.K24
