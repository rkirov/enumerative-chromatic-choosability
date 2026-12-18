/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.ChainP1Small
import Outerplanar.Wecc.P1Cert.K5_00
import Outerplanar.Wecc.P1Cert.K5_01
import Outerplanar.Wecc.P1Cert.K5_02
import Outerplanar.Wecc.P1Cert.K5_03
import Outerplanar.Wecc.P1Cert.K5_04
import Outerplanar.Wecc.P1Cert.K5_05
import Outerplanar.Wecc.P1Cert.K5_06

/-!
# Proposition P1c, `k = 5`

The 270 certificates (the structures of `genF 5` but the loops) cover the enumeration (`cov`,
assembled from the pieces `cov…` of the certificate modules by `cov_split`), so
`ChainSI 5 0 (ρ² (1 + ε₀))` (`chainSI_5`), with `ρ² (1 + ε₀) = 248/135`.

## Provenance

Proposition P1c of `ai_research_notes/k24free/FABLE_CHAINS.md` (Lemma D, §2.2, refereed CORRECT
in `ai_research_notes/k24free/REFEREE_CHAINS.md`).

Formalized by Claude.
-/

namespace Outerplanar.Wecc.P1K5

open Outerplanar.Wecc

/-- All certificates. -/
def data : CertData :=
  d00 ++ (d01 ++ (d02 ++ (d03 ++ (d04 ++ (d05 ++ (d06))))))

theorem ok : ∀ c ∈ data, StCert 5 248 135 c.1 c.2.1 c.2.2 :=
  forall_mem_append_of ok00 (forall_mem_append_of ok01 (forall_mem_append_of ok02
  (forall_mem_append_of ok03 (forall_mem_append_of ok04 (forall_mem_append_of ok05 (ok06))))))

theorem sub00 : ∀ x ∈ d00.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub01 : ∀ x ∈ d01.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub02 : ∀ x ∈ d02.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub03 : ∀ x ∈ d03.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub04 : ∀ x ∈ d04.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub05 : ∀ x ∈ d05.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub06 : ∀ x ∈ d06.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem node001 :
    Cov 5 ((TyL 5).drop 3) 5 ([] : SType) (data.map (·.1)) :=
  cov_split (1, true, false) rfl fun j hj => match j, hj with
  | 0, _ => cov_mono sub00 cov00_00
  | 1, _ => cov_mono sub00 cov00_01
  | 2, _ => cov_mono sub00 cov00_02
  | 3, _ => cov_mono sub00 cov00_03
  | 4, _ => cov_mono sub00 cov00_04
  | 5, _ => cov_mono sub00 cov00_05
  | n + 6, h => absurd h (by simp [tySize])

theorem node002 :
    Cov 5 ((TyL 5).drop 2) 5 ([] : SType) (data.map (·.1)) :=
  cov_split (1, false, true) rfl fun j hj => match j, hj with
  | 0, _ => node001
  | 1, _ => cov_mono sub01 cov01_00
  | 2, _ => cov_mono sub01 cov01_01
  | 3, _ => cov_mono sub01 cov01_02
  | 4, _ => cov_mono sub01 cov01_03
  | 5, _ => cov_mono sub01 cov01_04
  | n + 6, h => absurd h (by simp [tySize])

theorem node003 :
    Cov 5 ((TyL 5).drop 2) 4 [((1, false, false), 1)] (data.map (·.1)) :=
  cov_split (1, false, true) rfl fun j hj => match j, hj with
  | 0, _ => cov_mono sub02 cov02_00
  | 1, _ => cov_mono sub02 cov02_01
  | 2, _ => cov_mono sub02 cov02_02
  | 3, _ => cov_mono sub03 cov03_00
  | 4, _ => cov_mono sub03 cov03_01
  | n + 5, h => absurd h (by simp [tySize])

theorem node004 :
    Cov 5 ((TyL 5).drop 1) 5 ([] : SType) (data.map (·.1)) :=
  cov_split (1, false, false) rfl fun j hj => match j, hj with
  | 0, _ => node002
  | 1, _ => node003
  | 2, _ => cov_mono sub03 cov03_02
  | 3, _ => cov_mono sub03 cov03_03
  | 4, _ => cov_mono sub03 cov03_04
  | 5, _ => cov_mono sub03 cov03_05
  | n + 6, h => absurd h (by simp [tySize])

theorem node005 :
    Cov 5 ((TyL 5).drop 2) 4 [((0, true, true), 1)] (data.map (·.1)) :=
  cov_split (1, false, true) rfl fun j hj => match j, hj with
  | 0, _ => cov_mono sub04 cov04_00
  | 1, _ => cov_mono sub04 cov04_01
  | 2, _ => cov_mono sub04 cov04_02
  | 3, _ => cov_mono sub04 cov04_03
  | 4, _ => cov_mono sub04 cov04_04
  | n + 5, h => absurd h (by simp [tySize])

theorem node006 :
    Cov 5 ((TyL 5).drop 1) 4 [((0, true, true), 1)] (data.map (·.1)) :=
  cov_split (1, false, false) rfl fun j hj => match j, hj with
  | 0, _ => node005
  | 1, _ => cov_mono sub05 cov05_00
  | 2, _ => cov_mono sub05 cov05_01
  | 3, _ => cov_mono sub05 cov05_02
  | 4, _ => cov_mono sub05 cov05_03
  | n + 5, h => absurd h (by simp [tySize])

theorem node007 :
    Cov 5 ((TyL 5).drop 0) 5 ([] : SType) (data.map (·.1)) :=
  cov_split (0, true, true) rfl fun j hj => match j, hj with
  | 0, _ => node004
  | 1, _ => node006
  | 2, _ => cov_mono sub06 cov06_00
  | 3, _ => cov_mono sub06 cov06_01
  | 4, _ => cov_mono sub06 cov06_02
  | 5, _ => cov_mono sub06 cov06_03
  | n + 6, h => absurd h (by simp [tySize])

theorem cov : Cov 5 ((TyL 5).drop 0) 5 [] (data.map (·.1)) := node007

end Outerplanar.Wecc.P1K5

namespace Outerplanar.Wecc

/-- **Proposition P1c, `k = 5`.** -/
theorem chainSI_5 : ChainSI 5 0 (rho 5 ^ 2 * (1 + eps0 5)) := by
  have e : rho 5 ^ 2 * (1 + eps0 5) = ((248 : ℕ) : ℝ) / (135 : ℕ) := by
    norm_num [rho, eps0]
  rw [e]
  exact chainSI_of_data (by norm_num) (by norm_num) (by norm_num) P1K5.data P1K5.cov
    P1K5.ok

end Outerplanar.Wecc
