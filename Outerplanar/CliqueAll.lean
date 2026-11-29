/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Blocks
import Outerplanar.CliqueBlocks

/-!
# Blocks that are polygon dissections or complete graphs: `k`-ECC for every `k ≥ 3`

**`ecc_of_blocksK_of_three_le`**: a graph with a block decomposition whose blocks are polygon
dissections or complete graphs (`BlockDecompK`, `Outerplanar/CliqueBlocks.lean`) is `k`-ECC for
every `k ≥ 3`. The two cases:

* **No complete block on four or more vertices.** A complete graph on two or three vertices is a
  polygon dissection, so the decomposition is a `BlockDecomp`, and `ecc_of_blocks_of_three_le`
  (`Outerplanar/Blocks.lean`) applies.
* **A complete block on at least four vertices.** For `k ≥ 4` this is `ecc_of_blocksK_of_four_le`
  (the clique lemma of `Outerplanar/CliqueLemma.lean`). For `k = 3` the graph has a 4-clique, so
  it has no proper 3-colouring, and `P(G, 3) = 0 ≤ P(G, L)`.

This class contains the graphs with no `K₂,₃` minor, whose 2-connected blocks are outerplanar or
`K₄`. That classical fact is not formalized here. Paper proof:
`ai_research_notes/K23_MINOR_FREE_EXPLORE_2026-11-29.md`. Formalized by Claude.
-/

namespace Outerplanar

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ι : Type}

/-- A complete graph on at most three vertices is a polygon dissection. -/
theorem isDissection_top_of_le_three {n : ℕ} (hn : n ≤ 3) :
    IsDissection (⊤ : SimpleGraph (Fin n)) := by
  refine ⟨fun i j h => ?_, fun i j _ _ hij => hij, fun a b c d hab hbc hcd _ _ => ?_⟩
  · simp only [SimpleGraph.top_adj, ne_eq]
    intro e; rw [e] at h; omega
  · have := d.isLt
    have h1 : a.val < b.val := hab
    have h2 : b.val < c.val := hbc
    have h3 : c.val < d.val := hcd
    omega

/-- Without complete blocks on four or more vertices, a `BlockDecompK` is a `BlockDecomp`. -/
def BlockDecompK.toBlockDecomp (D : BlockDecompK G ι)
    (h : ∀ i, D.H i = ⊤ → D.n i ≤ 3) : BlockDecomp G ι where
  n := D.n
  H := D.H
  ψ := D.ψ
  two_le := D.two_le
  diss i := by
    rcases D.diss i with hd | ht
    · exact hd
    · rw [ht]; exact isDissection_top_of_le_three (h i ht)
  inj := D.inj
  adj := D.adj
  meet := D.meet
  tree := D.tree

/-- A complete block on at least four vertices rules out proper 3-colourings. -/
theorem BlockDecompK.not_colorable_three (D : BlockDecompK G ι) {i : ι} (ht : D.H i = ⊤)
    (h4 : 4 ≤ D.n i) : ¬ G.Colorable 3 := by
  intro hc
  have hclq : G.IsClique ((univ : Finset (Fin (D.n i))).image (D.ψ i) : Set V) := by
    intro x hx y hy hxy
    simp only [coe_image, coe_univ, Set.image_univ, Set.mem_range] at hx hy
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    rw [BlockDecompK.adj_block, ht]
    exact fun e => hxy (by rw [e])
  have hle := hclq.card_le_of_colorable hc
  rw [card_image_of_injective _ (D.inj i), card_univ, Fintype.card_fin] at hle
  omega

/-- **Every graph whose blocks are polygon dissections or complete graphs is `k`-ECC for every
`k ≥ 3`.** -/
theorem ecc_of_blocksK_of_three_le {k : ℕ} (hk : 3 ≤ k) (D : BlockDecompK G ι) :
    G.ECCAt k := by
  by_cases h : ∀ i, D.H i = ⊤ → D.n i ≤ 3
  · exact ecc_of_blocks_of_three_le hk (D.toBlockDecomp h)
  · push Not at h
    obtain ⟨i, ht, h4⟩ := h
    rcases Nat.lt_or_ge k 4 with hk4 | hk4
    · obtain rfl : k = 3 := by omega
      intro L _
      rw [SimpleGraph.colConst_eq_zero_iff_not_colorable.mpr
        (D.not_colorable_three ht (by omega))]
      exact Nat.zero_le _
    · exact ecc_of_blocksK_of_four_le hk4 D

end Outerplanar
