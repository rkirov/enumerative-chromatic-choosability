/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Minor.BlockSteps
import Outerplanar.Minor.Extend
import Outerplanar.CliqueAll

/-!
# `K₂,₃`-minor-free graphs have a block decomposition

* `blockDecompK_of_not_K23`: **every graph with no `K₂,₃` minor has a decomposition into
  blocks that are polygon dissections or complete graphs** (`BlockDecompK`);
* `ecc_of_not_K23`: **every graph with no `K₂,₃` minor is `k`-ECC for every `k ≥ 3`**, by
  `ecc_of_blocksK_of_three_le` (`Outerplanar/CliqueAll.lean`).

The proof applies the induction principle `induction_of_not_K23` to `HasBD G U`
(`Outerplanar/Minor/BlockSteps.lean`). The empty, pendant and hanging-triangle steps are in
`BlockSteps`. The ear step is `hasBD_ear`: an ear on an edge `uv` extends the unique block
containing `uv`.

* If that block is complete on at least four vertices, there is a Theta certificate.
* If `uv` is a chord of a polygon dissection, there is a Theta certificate.
* Otherwise the block is rotated so that `uv` is its closing edge, the ear is reversed if
  needed, and it is appended (`hasBD_ear_oriented`, with `extH` of
  `Outerplanar/Minor/Extend.lean`). The bookkeeping is `glue`
  (`Outerplanar/Minor/Glue.lean`), with index type `Option {j // j ≠ i}`.

## Provenance

Paper proof: `ai_research_notes/k23free/FABLE_EXISTENCE_IDEAS.md`, §4 and §7 (Fable subagent,
refereed by Claude, 2026-11-29). The `k ≥ 3` theorem for `BlockDecompK` is
`ecc_of_blocksK_of_three_le`.

Formalized by Claude.
-/

set_option linter.unusedSectionVars false

namespace Outerplanar

open Finset SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V]

section Ear

variable {G : SimpleGraph V}

/-- **An ear on the closing edge of a rotated dissection block.** The block `i` is a polygon
dissection, `q` follows `p` around its cycle, and the ear `y` runs from a neighbour of `ψ p` to
a neighbour of `ψ q`. -/
theorem hasBD_ear_oriented {S : Finset V} {ι : Type}
    (D : BlockDecompK (restrict G (S : Set V)) ι) (i : ι) (hd : IsDissection (D.H i))
    (p q : Fin (D.n i)) (hpq : q.val = p.val + 1 ∨ (q.val = 0 ∧ p.val + 1 = D.n i)) {m : ℕ}
    (hm : 1 ≤ m) (y : Fin m → V) (hinj : Function.Injective y) (hyS : ∀ j, y j ∉ S)
    (hold : ∀ j, ∀ z ∈ S, G.Adj (y j) z ↔
      (j.val = 0 ∧ z = D.ψ i p) ∨ (j.val + 1 = m ∧ z = D.ψ i q))
    (hnew : ∀ j j', G.Adj (y j) (y j') ↔ j.val + 1 = j'.val ∨ j'.val + 1 = j.val) :
    HasBD G (S ∪ univ.image y) := by
  classical
  have h2 := D.two_le i
  have : NeZero (D.n i) := ⟨by omega⟩
  set ψ₀ := D.vψ i q with hψ₀def
  set H₀ := D.vH i q with hH₀def
  have hlast : ψ₀ ⟨D.n i - 1, by omega⟩ = D.ψ i p := by
    show D.ψ i (⟨D.n i - 1, _⟩ + q) = D.ψ i p
    congr 1
    apply Fin.ext
    rw [Fin.val_add]
    simp only
    rcases hpq with e | ⟨e1, e2⟩
    · rw [e, show D.n i - 1 + (p.val + 1) = D.n i + p.val by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt p.isLt]
    · rw [e1, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
      omega
  have hfirst : ψ₀ ⟨0, by omega⟩ = D.ψ i q := by
    show D.ψ i (⟨0, _⟩ + q) = D.ψ i q
    congr 1
    apply Fin.ext
    rw [Fin.val_add]
    simp only [Nat.zero_add]
    exact Nat.mod_eq_of_lt q.isLt
  have hinj₀ : Function.Injective ψ₀ := D.view_inj i q
  have hcov : ∀ a, ψ₀ (a - q) = D.ψ i a := fun a => by
    show D.ψ i (a - q + q) = D.ψ i a
    rw [sub_add_cancel]
  have hmem₀ : ∀ k, ψ₀ k ∈ S := fun k => D.mem_restrict i _
  have hsub : S ⊆ S ∪ univ.image y := subset_union_left
  have hyU : ∀ j, y j ∈ S ∪ univ.image y :=
    fun j => mem_union_right _ (mem_image_of_mem _ (mem_univ j))
  have hmemU : ∀ z ∈ S ∪ univ.image y, z ∉ S → ∃ j, y j = z := by
    intro z hz hzS
    rcases mem_union.mp hz with h | h
    · exact absurd h hzS
    · obtain ⟨j, -, rfl⟩ := mem_image.mp h
      exact ⟨j, rfl⟩
  -- the three kinds of adjacency of the extended block
  have h00 : ∀ k l, (restrict G ((S ∪ univ.image y : Finset V) : Set V)).Adj (ψ₀ k) (ψ₀ l) ↔
      H₀.Adj k l := by
    intro k l
    rw [restrict_adj, ← BlockDecompK.view_adj (D := D) i q k l, restrict_adj]
    exact ⟨fun h => ⟨h.1, hmem₀ k, hmem₀ l⟩, fun h => ⟨h.1, hsub (hmem₀ k), hsub (hmem₀ l)⟩⟩
  have h10 : ∀ j k, (restrict G ((S ∪ univ.image y : Finset V) : Set V)).Adj (y j) (ψ₀ k) ↔
      (j.val = 0 ∧ k.val + 1 = D.n i) ∨ (j.val + 1 = m ∧ k.val = 0) := by
    intro j k
    have e1 : ψ₀ k = D.ψ i p ↔ k.val + 1 = D.n i := by
      rw [← hlast]
      constructor
      · intro e
        have := congrArg Fin.val (hinj₀ e)
        simp only at this
        omega
      · intro e
        congr 1
        exact Fin.ext (by simp only; omega)
    have e2 : ψ₀ k = D.ψ i q ↔ k.val = 0 := by
      rw [← hfirst]
      constructor
      · intro e
        have := congrArg Fin.val (hinj₀ e)
        simpa using this
      · intro e
        congr 1
        exact Fin.ext e
    have := hold j _ (hmem₀ k)
    rw [e1, e2] at this
    rw [restrict_adj, ← this]
    exact ⟨fun h => h.1, fun h => ⟨h, hyU j, hsub (hmem₀ k)⟩⟩
  have h11 : ∀ j j', (restrict G ((S ∪ univ.image y : Finset V) : Set V)).Adj (y j) (y j') ↔
      j.val + 1 = j'.val ∨ j'.val + 1 = j.val := by
    intro j j'
    rw [restrict_adj, ← hnew]
    exact ⟨fun h => h.1, fun h => ⟨h, hyU j, hyU j'⟩⟩
  have hH := extH_adj_iff (by omega) hm h00 h10 h11
  have hinj' : Function.Injective (extψ ψ₀ y) :=
    extψ_injective hinj₀ hinj (fun k j e => hyS j (by rw [← e]; exact hmem₀ k))
  have hψlt : ∀ k : Fin (D.n i), extψ ψ₀ y ⟨k.val, by omega⟩ = ψ₀ k :=
    fun k => extψ_lt ψ₀ y k.isLt
  have hψge : ∀ j : Fin m, extψ ψ₀ y ⟨D.n i + j.val, by omega⟩ = y j := by
    intro j
    rw [extψ_ge ψ₀ y (by simp only; omega)]
    congr 1
    exact Fin.ext (by simp only; omega)
  have hlabel : ∀ c, ∃ a', extψ ψ₀ y a' = D.ψ i c :=
    fun c => ⟨_, (hψlt (c - q)).trans (hcov c)⟩
  have hcore : ∀ a', extψ ψ₀ y a' ∈ (S : Set V) → ∃ c, extψ ψ₀ y a' = D.ψ i c := by
    intro a' ha'
    by_cases h : a'.val < D.n i
    · rw [extψ_lt _ _ h]
      exact ⟨_, rfl⟩
    · rw [extψ_ge _ _ h] at ha'
      exact absurd ha' (hyS _)
  refine ⟨Option {j // j ≠ i}, glue D Subtype.val Subtype.val_injective (extH H₀ m)
    (extψ ψ₀ y) (restrict_sub_iff hsub) (by omega)
    (Or.inl (extH_diss (isDissection_rot hd q))) hinj' hH ?_ ?_ ?_ ?_ ?_⟩
  · rintro v z ⟨hvz, hv, hz⟩ hvS
    obtain ⟨j, rfl⟩ := hmemU v hv hvS
    refine ⟨⟨_, hψge j⟩, ?_⟩
    by_cases hzS : z ∈ S
    · rcases (hold j z hzS).mp hvz with ⟨-, rfl⟩ | ⟨-, rfl⟩
      exacts [hlabel p, hlabel q]
    · obtain ⟨j', rfl⟩ := hmemU z hz hzS
      exact ⟨_, hψge j'⟩
  · intro i' hi' a
    have : i' = i := by
      by_contra h
      exact hi' ⟨i', h⟩ rfl
    subst this
    exact hlabel a
  · intro j a b a' b' ha hb
    obtain ⟨c, hc⟩ := hcore a' (by rw [ha]; exact D.mem_restrict _ a)
    obtain ⟨d, hd'⟩ := hcore b' (by rw [hb]; exact D.mem_restrict _ b)
    have := D.meet i j.val (Ne.symm j.2) c d a b (hc.symm.trans ha) (hd'.symm.trans hb)
    subst this
    exact D.inj _ (ha.symm.trans (hc.trans (hd'.symm.trans hb)))
  · intro j c d hc hd
    obtain ⟨c', hc'⟩ := hcore c hc
    obtain ⟨d', hd'⟩ := hcore d hd
    rw [hc', hd']
    exact BlockDecompK.block_reach
      (fun a b h => BlockDecompK.notMem_blockEdgeSet (Ne.symm j.2) h) c' d'
  · intro a b hab ha hb hr
    obtain ⟨c, hc⟩ := hcore a ha
    obtain ⟨d, hd'⟩ := hcore b hb
    have hcd : c ≠ d := fun e => hab (hinj' (by rw [hc, hd', e]))
    apply D.tree i c d hcd
    rw [hc, hd'] at hr
    refine hr.mono fun u w huw => ?_
    rw [deleteEdges_adj] at huw ⊢
    refine ⟨huw.1, fun hmem => huw.2 ?_⟩
    obtain ⟨a₁, b₁, hab₁, rfl, rfl⟩ := mem_blockEdgeSet_iff.mp hmem
    obtain ⟨a₁', ha₁⟩ := hlabel a₁
    obtain ⟨b₁', hb₁⟩ := hlabel b₁
    rw [← ha₁, ← hb₁]
    refine ⟨a₁', b₁', (hH a₁' b₁').mpr ?_, rfl⟩
    rw [ha₁, hb₁]
    exact ⟨D.adj_restrict.mpr hab₁, hsub (D.mem_restrict _ _), hsub (D.mem_restrict _ _)⟩

/-- **An ear on an edge.** -/
theorem hasBD_ear (hG : ¬ IsMinor (completeBipartiteGraph (Fin 2) (Fin 3)) G) (S : Finset V)
    (m : ℕ) (hm : 1 ≤ m) (u v : V) (hu : u ∈ S) (hv : v ∈ S) (huv : G.Adj u v)
    (x : Fin m → V) (hinj : Function.Injective x) (hxS : ∀ j, x j ∉ S) (hS : HasBD G S)
    (hold : ∀ j, ∀ y ∈ S, G.Adj (x j) y ↔ (j.val = 0 ∧ y = u) ∨ (j.val + 1 = m ∧ y = v))
    (hnew : ∀ j j', G.Adj (x j) (x j') ↔ j.val + 1 = j'.val ∨ j'.val + 1 = j.val) :
    HasBD G (S ∪ univ.image x) := by
  obtain ⟨ι, ⟨D⟩⟩ := hS
  obtain ⟨i, a, b, hab, rfl, rfl⟩ := (D.adj _ _).mp ⟨huv, hu, hv⟩
  obtain ⟨Y, hY, hYS, hY0, hY1⟩ := ear_set hm x hxS hnew
  have hYa : Attached G (D.ψ i a) Y := ⟨_, hY0, ((hold _ _ hu).mpr (Or.inl ⟨rfl, rfl⟩)).symm⟩
  have hYb : Attached G (D.ψ i b) Y :=
    ⟨_, hY1, ((hold _ _ hv).mpr (Or.inr ⟨by show m - 1 + 1 = m; omega, rfl⟩)).symm⟩
  have hab' : a ≠ b := hab.ne
  have hdi : IsDissection (D.H i) := by
    rcases D.diss i with hd | ht
    · exact hd
    · by_cases h3 : D.n i ≤ 3
      · rw [ht]
        exact isDissection_top_of_le_three h3
      · exact absurd (theta_isMinor (theta_of_top D ht (by omega) hab' hY hYS hYa hYb)) hG
  have hne : a.val ≠ b.val := fun e => hab' (Fin.ext e)
  have hbn := b.isLt
  have han := a.isLt
  by_cases h1 : b.val = a.val + 1 ∨ (b.val = 0 ∧ a.val + 1 = D.n i)
  · exact hasBD_ear_oriented D i hdi a b h1 hm x hinj hxS hold hnew
  by_cases h2 : a.val = b.val + 1 ∨ (a.val = 0 ∧ b.val + 1 = D.n i)
  · -- the ear reversed
    have himg : univ.image (fun j : Fin m => x j.rev) = univ.image x := by
      ext z
      simp only [mem_image, mem_univ, true_and]
      exact ⟨fun ⟨j, h⟩ => ⟨j.rev, h⟩, fun ⟨j, h⟩ => ⟨j.rev, by rw [Fin.rev_rev]; exact h⟩⟩
    rw [← himg]
    refine hasBD_ear_oriented D i hdi b a h2 hm (fun j => x j.rev)
      (hinj.comp Fin.rev_injective) (fun j => hxS _) ?_ ?_
    · intro j z hz
      rw [hold _ z hz, Fin.val_rev]
      have := j.isLt
      constructor
      · rintro (⟨h, rfl⟩ | ⟨h, rfl⟩)
        · exact Or.inr ⟨by omega, rfl⟩
        · exact Or.inl ⟨by omega, rfl⟩
      · rintro (⟨h, rfl⟩ | ⟨h, rfl⟩)
        · exact Or.inr ⟨by omega, rfl⟩
        · exact Or.inl ⟨by omega, rfl⟩
    · intro j j'
      rw [hnew, Fin.val_rev, Fin.val_rev]
      have := j.isLt
      have := j'.isLt
      omega
  -- a chord
  exfalso
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact hG (theta_isMinor (theta_of_chord D hdi (a := a) (b := b) (by omega) (by omega)
      hY hYS hYa hYb))
  · exact hG (theta_isMinor (theta_of_chord D hdi (a := b) (b := a) (by omega) (by omega)
      hY hYS hYb hYa))

end Ear

/-- **Every graph with no `K₂,₃` minor has a decomposition into blocks that are polygon
dissections or complete graphs.** -/
theorem blockDecompK_of_not_K23 (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : ¬ IsMinor (completeBipartiteGraph (Fin 2) (Fin 3)) G) :
    ∃ ι : Type, Nonempty (BlockDecompK G ι) := by
  obtain ⟨ι, ⟨D⟩⟩ := induction_of_not_K23 G h (HasBD G) hasBD_empty
    (fun S x hx hS hdeg => hasBD_pendant S x hx hS hdeg)
    (fun S m hm u v hu hv huv x hinj hxS hS hold hnew =>
      hasBD_ear h S m hm u v hu hv huv x hinj hxS hS hold hnew)
    (fun S w hw x hinj hxS hS hold hnew => hasBD_star S hS w hw (by omega) x hinj hxS hold hnew)
  have e : restrict G ((univ : Finset V) : Set V) = G := by
    ext a b
    simp [restrict_adj]
  exact ⟨ι, ⟨e ▸ D⟩⟩

/-- **Every graph with no `K₂,₃` minor is `k`-ECC for every `k ≥ 3`.** -/
theorem ecc_of_not_K23 (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 3 ≤ k)
    (h : ¬ IsMinor (completeBipartiteGraph (Fin 2) (Fin 3)) G) : G.ECCAt k := by
  obtain ⟨ι, ⟨D⟩⟩ := blockDecompK_of_not_K23 G h
  exact ecc_of_blocksK_of_three_le hk D

end Outerplanar
