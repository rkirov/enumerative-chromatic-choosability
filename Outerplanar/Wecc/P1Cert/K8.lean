/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/
import Outerplanar.Wecc.ChainP1Small
import Outerplanar.Wecc.P1Cert.K8_00
import Outerplanar.Wecc.P1Cert.K8_01
import Outerplanar.Wecc.P1Cert.K8_02
import Outerplanar.Wecc.P1Cert.K8_03
import Outerplanar.Wecc.P1Cert.K8_04
import Outerplanar.Wecc.P1Cert.K8_05
import Outerplanar.Wecc.P1Cert.K8_06
import Outerplanar.Wecc.P1Cert.K8_07
import Outerplanar.Wecc.P1Cert.K8_08
import Outerplanar.Wecc.P1Cert.K8_09
import Outerplanar.Wecc.P1Cert.K8_10
import Outerplanar.Wecc.P1Cert.K8_11
import Outerplanar.Wecc.P1Cert.K8_12
import Outerplanar.Wecc.P1Cert.K8_13
import Outerplanar.Wecc.P1Cert.K8_14
import Outerplanar.Wecc.P1Cert.K8_15
import Outerplanar.Wecc.P1Cert.K8_16
import Outerplanar.Wecc.P1Cert.K8_17
import Outerplanar.Wecc.P1Cert.K8_18
import Outerplanar.Wecc.P1Cert.K8_19
import Outerplanar.Wecc.P1Cert.K8_20
import Outerplanar.Wecc.P1Cert.K8_21
import Outerplanar.Wecc.P1Cert.K8_22
import Outerplanar.Wecc.P1Cert.K8_23
import Outerplanar.Wecc.P1Cert.K8_24
import Outerplanar.Wecc.P1Cert.K8_25
import Outerplanar.Wecc.P1Cert.K8_26
import Outerplanar.Wecc.P1Cert.K8_27
import Outerplanar.Wecc.P1Cert.K8_28
import Outerplanar.Wecc.P1Cert.K8_29
import Outerplanar.Wecc.P1Cert.K8_30
import Outerplanar.Wecc.P1Cert.K8_31
import Outerplanar.Wecc.P1Cert.K8_32
import Outerplanar.Wecc.P1Cert.K8_33
import Outerplanar.Wecc.P1Cert.K8_34
import Outerplanar.Wecc.P1Cert.K8_35
import Outerplanar.Wecc.P1Cert.K8_36
import Outerplanar.Wecc.P1Cert.K8_37
import Outerplanar.Wecc.P1Cert.K8_38
import Outerplanar.Wecc.P1Cert.K8_39
import Outerplanar.Wecc.P1Cert.K8_40
import Outerplanar.Wecc.P1Cert.K8_41
import Outerplanar.Wecc.P1Cert.K8_42
import Outerplanar.Wecc.P1Cert.K8_43
import Outerplanar.Wecc.P1Cert.K8_44
import Outerplanar.Wecc.P1Cert.K8_45
import Outerplanar.Wecc.P1Cert.K8_46
import Outerplanar.Wecc.P1Cert.K8_47
import Outerplanar.Wecc.P1Cert.K8_48
import Outerplanar.Wecc.P1Cert.K8_49
import Outerplanar.Wecc.P1Cert.K8_50
import Outerplanar.Wecc.P1Cert.K8_51
import Outerplanar.Wecc.P1Cert.K8_52
import Outerplanar.Wecc.P1Cert.K8_53
import Outerplanar.Wecc.P1Cert.K8_54
import Outerplanar.Wecc.P1Cert.K8_55
import Outerplanar.Wecc.P1Cert.K8_56
import Outerplanar.Wecc.P1Cert.K8_57
import Outerplanar.Wecc.P1Cert.K8_58
import Outerplanar.Wecc.P1Cert.K8_59
import Outerplanar.Wecc.P1Cert.K8_60
import Outerplanar.Wecc.P1Cert.K8_61
import Outerplanar.Wecc.P1Cert.K8_62
import Outerplanar.Wecc.P1Cert.K8_63
import Outerplanar.Wecc.P1Cert.K8_64
import Outerplanar.Wecc.P1Cert.K8_65
import Outerplanar.Wecc.P1Cert.K8_66
import Outerplanar.Wecc.P1Cert.K8_67
import Outerplanar.Wecc.P1Cert.K8_68
import Outerplanar.Wecc.P1Cert.K8_69
import Outerplanar.Wecc.P1Cert.K8_70
import Outerplanar.Wecc.P1Cert.K8_71
import Outerplanar.Wecc.P1Cert.K8_72
import Outerplanar.Wecc.P1Cert.K8_73
import Outerplanar.Wecc.P1Cert.K8_74
import Outerplanar.Wecc.P1Cert.K8_75
import Outerplanar.Wecc.P1Cert.K8_76
import Outerplanar.Wecc.P1Cert.K8_77
import Outerplanar.Wecc.P1Cert.K8_78
import Outerplanar.Wecc.P1Cert.K8_79
import Outerplanar.Wecc.P1Cert.K8_80

/-!
# Proposition P1c, `k = 8`

The 2976 certificates (the structures of `genF 8` but the loops) cover the enumeration (`cov`,
assembled from the pieces `cov…` of the certificate modules by `cov_split`), so
`ChainSI 8 0 (ρ² (1 + ε₀))` (`chainSI_8`), with `ρ² (1 + ε₀) = 11809/8640`.

## Provenance

Proposition P1c of `ai_research_notes/k24free/FABLE_CHAINS.md` (Lemma D, §2.2, refereed CORRECT
in `ai_research_notes/k24free/REFEREE_CHAINS.md`).

Formalized by Claude.
-/

namespace Outerplanar.Wecc.P1K8

open Outerplanar.Wecc

/-- All certificates. -/
def data : CertData :=
  d00 ++ (d01 ++ (d02 ++ (d03 ++ (d04 ++ (d05 ++ (d06 ++ (d07 ++ (d08 ++ (d09 ++ (d10 ++ (d11 ++
  (d12 ++ (d13 ++ (d14 ++ (d15 ++ (d16 ++ (d17 ++ (d18 ++ (d19 ++ (d20 ++ (d21 ++ (d22 ++ (d23 ++
  (d24 ++ (d25 ++ (d26 ++ (d27 ++ (d28 ++ (d29 ++ (d30 ++ (d31 ++ (d32 ++ (d33 ++ (d34 ++ (d35 ++
  (d36 ++ (d37 ++ (d38 ++ (d39 ++ (d40 ++ (d41 ++ (d42 ++ (d43 ++ (d44 ++ (d45 ++ (d46 ++ (d47 ++
  (d48 ++ (d49 ++ (d50 ++ (d51 ++ (d52 ++ (d53 ++ (d54 ++ (d55 ++ (d56 ++ (d57 ++ (d58 ++ (d59 ++
  (d60 ++ (d61 ++ (d62 ++ (d63 ++ (d64 ++ (d65 ++ (d66 ++ (d67 ++ (d68 ++ (d69 ++ (d70 ++ (d71 ++
  (d72 ++ (d73 ++ (d74 ++ (d75 ++ (d76 ++ (d77 ++ (d78 ++ (d79 ++
  (d80))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem ok : ∀ c ∈ data, StCert 8 11809 8640 c.1 c.2.1 c.2.2 :=
  forall_mem_append_of ok00 (forall_mem_append_of ok01 (forall_mem_append_of ok02
  (forall_mem_append_of ok03 (forall_mem_append_of ok04 (forall_mem_append_of ok05
  (forall_mem_append_of ok06 (forall_mem_append_of ok07 (forall_mem_append_of ok08
  (forall_mem_append_of ok09 (forall_mem_append_of ok10 (forall_mem_append_of ok11
  (forall_mem_append_of ok12 (forall_mem_append_of ok13 (forall_mem_append_of ok14
  (forall_mem_append_of ok15 (forall_mem_append_of ok16 (forall_mem_append_of ok17
  (forall_mem_append_of ok18 (forall_mem_append_of ok19 (forall_mem_append_of ok20
  (forall_mem_append_of ok21 (forall_mem_append_of ok22 (forall_mem_append_of ok23
  (forall_mem_append_of ok24 (forall_mem_append_of ok25 (forall_mem_append_of ok26
  (forall_mem_append_of ok27 (forall_mem_append_of ok28 (forall_mem_append_of ok29
  (forall_mem_append_of ok30 (forall_mem_append_of ok31 (forall_mem_append_of ok32
  (forall_mem_append_of ok33 (forall_mem_append_of ok34 (forall_mem_append_of ok35
  (forall_mem_append_of ok36 (forall_mem_append_of ok37 (forall_mem_append_of ok38
  (forall_mem_append_of ok39 (forall_mem_append_of ok40 (forall_mem_append_of ok41
  (forall_mem_append_of ok42 (forall_mem_append_of ok43 (forall_mem_append_of ok44
  (forall_mem_append_of ok45 (forall_mem_append_of ok46 (forall_mem_append_of ok47
  (forall_mem_append_of ok48 (forall_mem_append_of ok49 (forall_mem_append_of ok50
  (forall_mem_append_of ok51 (forall_mem_append_of ok52 (forall_mem_append_of ok53
  (forall_mem_append_of ok54 (forall_mem_append_of ok55 (forall_mem_append_of ok56
  (forall_mem_append_of ok57 (forall_mem_append_of ok58 (forall_mem_append_of ok59
  (forall_mem_append_of ok60 (forall_mem_append_of ok61 (forall_mem_append_of ok62
  (forall_mem_append_of ok63 (forall_mem_append_of ok64 (forall_mem_append_of ok65
  (forall_mem_append_of ok66 (forall_mem_append_of ok67 (forall_mem_append_of ok68
  (forall_mem_append_of ok69 (forall_mem_append_of ok70 (forall_mem_append_of ok71
  (forall_mem_append_of ok72 (forall_mem_append_of ok73 (forall_mem_append_of ok74
  (forall_mem_append_of ok75 (forall_mem_append_of ok76 (forall_mem_append_of ok77
  (forall_mem_append_of ok78 (forall_mem_append_of ok79
  (ok80))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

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

theorem sub07 : ∀ x ∈ d07.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub08 : ∀ x ∈ d08.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub09 : ∀ x ∈ d09.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub10 : ∀ x ∈ d10.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub11 : ∀ x ∈ d11.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub12 : ∀ x ∈ d12.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub13 : ∀ x ∈ d13.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub14 : ∀ x ∈ d14.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub15 : ∀ x ∈ d15.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub16 : ∀ x ∈ d16.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub17 : ∀ x ∈ d17.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub18 : ∀ x ∈ d18.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub19 : ∀ x ∈ d19.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub20 : ∀ x ∈ d20.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub21 : ∀ x ∈ d21.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub22 : ∀ x ∈ d22.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub23 : ∀ x ∈ d23.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub24 : ∀ x ∈ d24.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub25 : ∀ x ∈ d25.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub26 : ∀ x ∈ d26.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub27 : ∀ x ∈ d27.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub28 : ∀ x ∈ d28.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub29 : ∀ x ∈ d29.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub30 : ∀ x ∈ d30.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub31 : ∀ x ∈ d31.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub32 : ∀ x ∈ d32.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub33 : ∀ x ∈ d33.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub34 : ∀ x ∈ d34.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub35 : ∀ x ∈ d35.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub36 : ∀ x ∈ d36.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub37 : ∀ x ∈ d37.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub38 : ∀ x ∈ d38.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub39 : ∀ x ∈ d39.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub40 : ∀ x ∈ d40.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub41 : ∀ x ∈ d41.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub42 : ∀ x ∈ d42.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub43 : ∀ x ∈ d43.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub44 : ∀ x ∈ d44.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub45 : ∀ x ∈ d45.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub46 : ∀ x ∈ d46.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub47 : ∀ x ∈ d47.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub48 : ∀ x ∈ d48.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub49 : ∀ x ∈ d49.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub50 : ∀ x ∈ d50.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub51 : ∀ x ∈ d51.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub52 : ∀ x ∈ d52.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub53 : ∀ x ∈ d53.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub54 : ∀ x ∈ d54.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub55 : ∀ x ∈ d55.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub56 : ∀ x ∈ d56.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub57 : ∀ x ∈ d57.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub58 : ∀ x ∈ d58.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub59 : ∀ x ∈ d59.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub60 : ∀ x ∈ d60.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub61 : ∀ x ∈ d61.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub62 : ∀ x ∈ d62.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub63 : ∀ x ∈ d63.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub64 : ∀ x ∈ d64.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub65 : ∀ x ∈ d65.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub66 : ∀ x ∈ d66.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub67 : ∀ x ∈ d67.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub68 : ∀ x ∈ d68.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub69 : ∀ x ∈ d69.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub70 : ∀ x ∈ d70.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub71 : ∀ x ∈ d71.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub72 : ∀ x ∈ d72.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub73 : ∀ x ∈ d73.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub74 : ∀ x ∈ d74.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub75 : ∀ x ∈ d75.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub76 : ∀ x ∈ d76.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub77 : ∀ x ∈ d77.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub78 : ∀ x ∈ d78.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub79 : ∀ x ∈ d79.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem sub80 : ∀ x ∈ d80.map (·.1), x ∈ data.map (·.1) := by
  intro x hx
  simp only [data, List.map_append, List.mem_append]
  simp [hx]

theorem node001 :
    Cov 8 ((TyL 8).drop 7) 8 ([] : SType) (data.map (·.1)) :=
  cov_split (2, true, false) rfl fun j hj => match j, hj with
  | 0, _ => cov_mono sub00 cov00_00
  | 1, _ => cov_mono sub00 cov00_01
  | 2, _ => cov_mono sub00 cov00_02
  | 3, _ => cov_mono sub00 cov00_03
  | 4, _ => cov_mono sub00 cov00_04
  | n + 5, h => absurd h (by simp [tySize])

theorem node002 :
    Cov 8 ((TyL 8).drop 6) 8 ([] : SType) (data.map (·.1)) :=
  cov_split (2, false, true) rfl fun j hj => match j, hj with
  | 0, _ => node001
  | 1, _ => cov_mono sub01 cov01_00
  | 2, _ => cov_mono sub01 cov01_01
  | 3, _ => cov_mono sub01 cov01_02
  | 4, _ => cov_mono sub01 cov01_03
  | n + 5, h => absurd h (by simp [tySize])

theorem node003 :
    Cov 8 ((TyL 8).drop 5) 8 ([] : SType) (data.map (·.1)) :=
  cov_split (2, false, false) rfl fun j hj => match j, hj with
  | 0, _ => node002
  | 1, _ => cov_mono sub02 cov02_00
  | 2, _ => cov_mono sub02 cov02_01
  | 3, _ => cov_mono sub02 cov02_02
  | 4, _ => cov_mono sub02 cov02_03
  | n + 5, h => absurd h (by simp [tySize])

theorem node004 :
    Cov 8 ((TyL 8).drop 5) 7 [((1, true, true), 1)] (data.map (·.1)) :=
  cov_split (2, false, false) rfl fun j hj => match j, hj with
  | 0, _ => cov_mono sub03 cov03_00
  | 1, _ => cov_mono sub03 cov03_01
  | 2, _ => cov_mono sub03 cov03_02
  | 3, _ => cov_mono sub03 cov03_03
  | n + 4, h => absurd h (by simp [tySize])

theorem node005 :
    Cov 8 ((TyL 8).drop 4) 8 ([] : SType) (data.map (·.1)) :=
  cov_split (1, true, true) rfl fun j hj => match j, hj with
  | 0, _ => node003
  | 1, _ => node004
  | 2, _ => cov_mono sub03 cov03_04
  | 3, _ => cov_mono sub03 cov03_05
  | 4, _ => cov_mono sub03 cov03_06
  | 5, _ => cov_mono sub03 cov03_07
  | 6, _ => cov_mono sub03 cov03_08
  | 7, _ => cov_mono sub03 cov03_09
  | 8, _ => cov_mono sub03 cov03_10
  | n + 9, h => absurd h (by simp [tySize])

theorem node006 :
    Cov 8 ((TyL 8).drop 5) 7 [((1, true, false), 1)] (data.map (·.1)) :=
  cov_split (2, false, false) rfl fun j hj => match j, hj with
  | 0, _ => cov_mono sub04 cov04_00
  | 1, _ => cov_mono sub04 cov04_01
  | 2, _ => cov_mono sub05 cov05_00
  | 3, _ => cov_mono sub05 cov05_01
  | n + 4, h => absurd h (by simp [tySize])

theorem node007 :
    Cov 8 ((TyL 8).drop 4) 7 [((1, true, false), 1)] (data.map (·.1)) :=
  cov_split (1, true, true) rfl fun j hj => match j, hj with
  | 0, _ => node006
  | 1, _ => cov_mono sub05 cov05_02
  | 2, _ => cov_mono sub05 cov05_03
  | 3, _ => cov_mono sub05 cov05_04
  | 4, _ => cov_mono sub05 cov05_05
  | 5, _ => cov_mono sub05 cov05_06
  | 6, _ => cov_mono sub05 cov05_07
  | 7, _ => cov_mono sub05 cov05_08
  | n + 8, h => absurd h (by simp [tySize])

theorem node008 :
    Cov 8 ((TyL 8).drop 4) 6 [((1, true, false), 2)] (data.map (·.1)) :=
  cov_split (1, true, true) rfl fun j hj => match j, hj with
  | 0, _ => cov_mono sub06 cov06_00
  | 1, _ => cov_mono sub06 cov06_01
  | 2, _ => cov_mono sub06 cov06_02
  | 3, _ => cov_mono sub06 cov06_03
  | 4, _ => cov_mono sub06 cov06_04
  | 5, _ => cov_mono sub06 cov06_05
  | 6, _ => cov_mono sub06 cov06_06
  | n + 7, h => absurd h (by simp [tySize])

theorem node009 :
    Cov 8 ((TyL 8).drop 3) 8 ([] : SType) (data.map (·.1)) :=
  cov_split (1, true, false) rfl fun j hj => match j, hj with
  | 0, _ => node005
  | 1, _ => node007
  | 2, _ => node008
  | 3, _ => cov_mono sub07 cov07_00
  | 4, _ => cov_mono sub07 cov07_01
  | 5, _ => cov_mono sub07 cov07_02
  | 6, _ => cov_mono sub07 cov07_03
  | 7, _ => cov_mono sub07 cov07_04
  | 8, _ => cov_mono sub07 cov07_05
  | n + 9, h => absurd h (by simp [tySize])

theorem node010 :
    Cov 8 ((TyL 8).drop 5) 7 [((1, false, true), 1)] (data.map (·.1)) :=
  cov_split (2, false, false) rfl fun j hj => match j, hj with
  | 0, _ => cov_mono sub08 cov08_00
  | 1, _ => cov_mono sub08 cov08_01
  | 2, _ => cov_mono sub09 cov09_00
  | 3, _ => cov_mono sub09 cov09_01
  | n + 4, h => absurd h (by simp [tySize])

theorem node011 :
    Cov 8 ((TyL 8).drop 4) 7 [((1, false, true), 1)] (data.map (·.1)) :=
  cov_split (1, true, true) rfl fun j hj => match j, hj with
  | 0, _ => node010
  | 1, _ => cov_mono sub09 cov09_02
  | 2, _ => cov_mono sub09 cov09_03
  | 3, _ => cov_mono sub09 cov09_04
  | 4, _ => cov_mono sub09 cov09_05
  | 5, _ => cov_mono sub09 cov09_06
  | 6, _ => cov_mono sub09 cov09_07
  | 7, _ => cov_mono sub09 cov09_08
  | n + 8, h => absurd h (by simp [tySize])

theorem node012 :
    Cov 8 ((TyL 8).drop 4) 6 [((1, false, true), 1), ((1, true, false), 1)] (data.map (·.1)) :=
  cov_split (1, true, true) rfl fun j hj => match j, hj with
  | 0, _ => cov_mono sub10 cov10_00
  | 1, _ => cov_mono sub10 cov10_01
  | 2, _ => cov_mono sub10 cov10_02
  | 3, _ => cov_mono sub10 cov10_03
  | 4, _ => cov_mono sub10 cov10_04
  | 5, _ => cov_mono sub10 cov10_05
  | 6, _ => cov_mono sub10 cov10_06
  | n + 7, h => absurd h (by simp [tySize])

theorem node013 :
    Cov 8 ((TyL 8).drop 3) 7 [((1, false, true), 1)] (data.map (·.1)) :=
  cov_split (1, true, false) rfl fun j hj => match j, hj with
  | 0, _ => node011
  | 1, _ => node012
  | 2, _ => cov_mono sub11 cov11_00
  | 3, _ => cov_mono sub11 cov11_01
  | 4, _ => cov_mono sub11 cov11_02
  | 5, _ => cov_mono sub11 cov11_03
  | 6, _ => cov_mono sub11 cov11_04
  | 7, _ => cov_mono sub11 cov11_05
  | n + 8, h => absurd h (by simp [tySize])

theorem node014 :
    Cov 8 ((TyL 8).drop 4) 6 [((1, false, true), 2)] (data.map (·.1)) :=
  cov_split (1, true, true) rfl fun j hj => match j, hj with
  | 0, _ => cov_mono sub12 cov12_00
  | 1, _ => cov_mono sub12 cov12_01
  | 2, _ => cov_mono sub12 cov12_02
  | 3, _ => cov_mono sub12 cov12_03
  | 4, _ => cov_mono sub12 cov12_04
  | 5, _ => cov_mono sub12 cov12_05
  | 6, _ => cov_mono sub12 cov12_06
  | n + 7, h => absurd h (by simp [tySize])

theorem node015 :
    Cov 8 ((TyL 8).drop 3) 6 [((1, false, true), 2)] (data.map (·.1)) :=
  cov_split (1, true, false) rfl fun j hj => match j, hj with
  | 0, _ => node014
  | 1, _ => cov_mono sub13 cov13_00
  | 2, _ => cov_mono sub13 cov13_01
  | 3, _ => cov_mono sub13 cov13_02
  | 4, _ => cov_mono sub13 cov13_03
  | 5, _ => cov_mono sub13 cov13_04
  | 6, _ => cov_mono sub13 cov13_05
  | n + 7, h => absurd h (by simp [tySize])

theorem node016 :
    Cov 8 ((TyL 8).drop 3) 5 [((1, false, true), 3)] (data.map (·.1)) :=
  cov_split (1, true, false) rfl fun j hj => match j, hj with
  | 0, _ => cov_mono sub14 cov14_00
  | 1, _ => cov_mono sub14 cov14_01
  | 2, _ => cov_mono sub14 cov14_02
  | 3, _ => cov_mono sub14 cov14_03
  | 4, _ => cov_mono sub14 cov14_04
  | 5, _ => cov_mono sub14 cov14_05
  | n + 6, h => absurd h (by simp [tySize])

theorem node017 :
    Cov 8 ((TyL 8).drop 2) 8 ([] : SType) (data.map (·.1)) :=
  cov_split (1, false, true) rfl fun j hj => match j, hj with
  | 0, _ => node009
  | 1, _ => node013
  | 2, _ => node015
  | 3, _ => node016
  | 4, _ => cov_mono sub15 cov15_00
  | 5, _ => cov_mono sub15 cov15_01
  | 6, _ => cov_mono sub15 cov15_02
  | 7, _ => cov_mono sub15 cov15_03
  | 8, _ => cov_mono sub15 cov15_04
  | n + 9, h => absurd h (by simp [tySize])

theorem node018 :
    Cov 8 ((TyL 8).drop 5) 7 [((1, false, false), 1)] (data.map (·.1)) :=
  cov_split (2, false, false) rfl fun j hj => match j, hj with
  | 0, _ => cov_mono sub16 cov16_00
  | 1, _ => cov_mono sub17 cov17_00
  | 2, _ => cov_mono sub17 cov17_01
  | 3, _ => cov_mono sub17 cov17_02
  | n + 4, h => absurd h (by simp [tySize])

theorem node019 :
    Cov 8 ((TyL 8).drop 4) 7 [((1, false, false), 1)] (data.map (·.1)) :=
  cov_split (1, true, true) rfl fun j hj => match j, hj with
  | 0, _ => node018
  | 1, _ => cov_mono sub18 cov18_00
  | 2, _ => cov_mono sub18 cov18_01
  | 3, _ => cov_mono sub18 cov18_02
  | 4, _ => cov_mono sub18 cov18_03
  | 5, _ => cov_mono sub18 cov18_04
  | 6, _ => cov_mono sub18 cov18_05
  | 7, _ => cov_mono sub18 cov18_06
  | n + 8, h => absurd h (by simp [tySize])

theorem node020 :
    Cov 8 ((TyL 8).drop 4) 6 [((1, false, false), 1), ((1, true, false), 1)] (data.map (·.1)) :=
  cov_split (1, true, true) rfl fun j hj => match j, hj with
  | 0, _ => cov_mono sub19 cov19_00
  | 1, _ => cov_mono sub20 cov20_00
  | 2, _ => cov_mono sub20 cov20_01
  | 3, _ => cov_mono sub20 cov20_02
  | 4, _ => cov_mono sub20 cov20_03
  | 5, _ => cov_mono sub20 cov20_04
  | 6, _ => cov_mono sub20 cov20_05
  | n + 7, h => absurd h (by simp [tySize])

theorem node021 :
    Cov 8 ((TyL 8).drop 3) 7 [((1, false, false), 1)] (data.map (·.1)) :=
  cov_split (1, true, false) rfl fun j hj => match j, hj with
  | 0, _ => node019
  | 1, _ => node020
  | 2, _ => cov_mono sub20 cov20_06
  | 3, _ => cov_mono sub21 cov21_00
  | 4, _ => cov_mono sub21 cov21_01
  | 5, _ => cov_mono sub21 cov21_02
  | 6, _ => cov_mono sub21 cov21_03
  | 7, _ => cov_mono sub21 cov21_04
  | n + 8, h => absurd h (by simp [tySize])

theorem node022 :
    Cov 8 ((TyL 8).drop 4) 6 [((1, false, false), 1), ((1, false, true), 1)] (data.map (·.1)) :=
  cov_split (1, true, true) rfl fun j hj => match j, hj with
  | 0, _ => cov_mono sub22 cov22_00
  | 1, _ => cov_mono sub23 cov23_00
  | 2, _ => cov_mono sub23 cov23_01
  | 3, _ => cov_mono sub23 cov23_02
  | 4, _ => cov_mono sub23 cov23_03
  | 5, _ => cov_mono sub23 cov23_04
  | 6, _ => cov_mono sub23 cov23_05
  | n + 7, h => absurd h (by simp [tySize])

theorem node023 :
    Cov 8 ((TyL 8).drop 3) 6 [((1, false, false), 1), ((1, false, true), 1)] (data.map (·.1)) :=
  cov_split (1, true, false) rfl fun j hj => match j, hj with
  | 0, _ => node022
  | 1, _ => cov_mono sub23 cov23_06
  | 2, _ => cov_mono sub24 cov24_00
  | 3, _ => cov_mono sub24 cov24_01
  | 4, _ => cov_mono sub24 cov24_02
  | 5, _ => cov_mono sub24 cov24_03
  | 6, _ => cov_mono sub24 cov24_04
  | n + 7, h => absurd h (by simp [tySize])

theorem node024 :
    Cov 8 ((TyL 8).drop 3) 5 [((1, false, false), 1), ((1, false, true), 2)] (data.map (·.1)) :=
  cov_split (1, true, false) rfl fun j hj => match j, hj with
  | 0, _ => cov_mono sub25 cov25_00
  | 1, _ => cov_mono sub25 cov25_01
  | 2, _ => cov_mono sub26 cov26_00
  | 3, _ => cov_mono sub26 cov26_01
  | 4, _ => cov_mono sub26 cov26_02
  | 5, _ => cov_mono sub26 cov26_03
  | n + 6, h => absurd h (by simp [tySize])

theorem node025 :
    Cov 8 ((TyL 8).drop 2) 7 [((1, false, false), 1)] (data.map (·.1)) :=
  cov_split (1, false, true) rfl fun j hj => match j, hj with
  | 0, _ => node021
  | 1, _ => node023
  | 2, _ => node024
  | 3, _ => cov_mono sub26 cov26_04
  | 4, _ => cov_mono sub27 cov27_00
  | 5, _ => cov_mono sub27 cov27_01
  | 6, _ => cov_mono sub27 cov27_02
  | 7, _ => cov_mono sub27 cov27_03
  | n + 8, h => absurd h (by simp [tySize])

theorem node026 :
    Cov 8 ((TyL 8).drop 4) 6 [((1, false, false), 2)] (data.map (·.1)) :=
  cov_split (1, true, true) rfl fun j hj => match j, hj with
  | 0, _ => cov_mono sub28 cov28_00
  | 1, _ => cov_mono sub29 cov29_00
  | 2, _ => cov_mono sub29 cov29_01
  | 3, _ => cov_mono sub29 cov29_02
  | 4, _ => cov_mono sub29 cov29_03
  | 5, _ => cov_mono sub29 cov29_04
  | 6, _ => cov_mono sub29 cov29_05
  | n + 7, h => absurd h (by simp [tySize])

theorem node027 :
    Cov 8 ((TyL 8).drop 3) 6 [((1, false, false), 2)] (data.map (·.1)) :=
  cov_split (1, true, false) rfl fun j hj => match j, hj with
  | 0, _ => node026
  | 1, _ => cov_mono sub30 cov30_00
  | 2, _ => cov_mono sub31 cov31_00
  | 3, _ => cov_mono sub31 cov31_01
  | 4, _ => cov_mono sub31 cov31_02
  | 5, _ => cov_mono sub31 cov31_03
  | 6, _ => cov_mono sub31 cov31_04
  | n + 7, h => absurd h (by simp [tySize])

theorem node028 :
    Cov 8 ((TyL 8).drop 3) 5 [((1, false, false), 2), ((1, false, true), 1)] (data.map (·.1)) :=
  cov_split (1, true, false) rfl fun j hj => match j, hj with
  | 0, _ => cov_mono sub32 cov32_00
  | 1, _ => cov_mono sub33 cov33_00
  | 2, _ => cov_mono sub33 cov33_01
  | 3, _ => cov_mono sub33 cov33_02
  | 4, _ => cov_mono sub33 cov33_03
  | 5, _ => cov_mono sub33 cov33_04
  | n + 6, h => absurd h (by simp [tySize])

theorem node029 :
    Cov 8 ((TyL 8).drop 2) 6 [((1, false, false), 2)] (data.map (·.1)) :=
  cov_split (1, false, true) rfl fun j hj => match j, hj with
  | 0, _ => node027
  | 1, _ => node028
  | 2, _ => cov_mono sub34 cov34_00
  | 3, _ => cov_mono sub35 cov35_00
  | 4, _ => cov_mono sub35 cov35_01
  | 5, _ => cov_mono sub35 cov35_02
  | 6, _ => cov_mono sub35 cov35_03
  | n + 7, h => absurd h (by simp [tySize])

theorem node030 :
    Cov 8 ((TyL 8).drop 3) 5 [((1, false, false), 3)] (data.map (·.1)) :=
  cov_split (1, true, false) rfl fun j hj => match j, hj with
  | 0, _ => cov_mono sub36 cov36_00
  | 1, _ => cov_mono sub37 cov37_00
  | 2, _ => cov_mono sub37 cov37_01
  | 3, _ => cov_mono sub37 cov37_02
  | 4, _ => cov_mono sub37 cov37_03
  | 5, _ => cov_mono sub37 cov37_04
  | n + 6, h => absurd h (by simp [tySize])

theorem node031 :
    Cov 8 ((TyL 8).drop 2) 5 [((1, false, false), 3)] (data.map (·.1)) :=
  cov_split (1, false, true) rfl fun j hj => match j, hj with
  | 0, _ => node030
  | 1, _ => cov_mono sub38 cov38_00
  | 2, _ => cov_mono sub39 cov39_00
  | 3, _ => cov_mono sub39 cov39_01
  | 4, _ => cov_mono sub39 cov39_02
  | 5, _ => cov_mono sub39 cov39_03
  | n + 6, h => absurd h (by simp [tySize])

theorem node032 :
    Cov 8 ((TyL 8).drop 2) 4 [((1, false, false), 4)] (data.map (·.1)) :=
  cov_split (1, false, true) rfl fun j hj => match j, hj with
  | 0, _ => cov_mono sub40 cov40_00
  | 1, _ => cov_mono sub41 cov41_00
  | 2, _ => cov_mono sub41 cov41_01
  | 3, _ => cov_mono sub41 cov41_02
  | 4, _ => cov_mono sub41 cov41_03
  | n + 5, h => absurd h (by simp [tySize])

theorem node033 :
    Cov 8 ((TyL 8).drop 1) 8 ([] : SType) (data.map (·.1)) :=
  cov_split (1, false, false) rfl fun j hj => match j, hj with
  | 0, _ => node017
  | 1, _ => node025
  | 2, _ => node029
  | 3, _ => node031
  | 4, _ => node032
  | 5, _ => cov_mono sub42 cov42_00
  | 6, _ => cov_mono sub42 cov42_01
  | 7, _ => cov_mono sub42 cov42_02
  | 8, _ => cov_mono sub42 cov42_03
  | n + 9, h => absurd h (by simp [tySize])

theorem node034 :
    Cov 8 ((TyL 8).drop 5) 7 [((0, true, true), 1)] (data.map (·.1)) :=
  cov_split (2, false, false) rfl fun j hj => match j, hj with
  | 0, _ => cov_mono sub43 cov43_00
  | 1, _ => cov_mono sub43 cov43_01
  | 2, _ => cov_mono sub44 cov44_00
  | 3, _ => cov_mono sub44 cov44_01
  | n + 4, h => absurd h (by simp [tySize])

theorem node035 :
    Cov 8 ((TyL 8).drop 4) 7 [((0, true, true), 1)] (data.map (·.1)) :=
  cov_split (1, true, true) rfl fun j hj => match j, hj with
  | 0, _ => node034
  | 1, _ => cov_mono sub44 cov44_02
  | 2, _ => cov_mono sub44 cov44_03
  | 3, _ => cov_mono sub44 cov44_04
  | 4, _ => cov_mono sub44 cov44_05
  | 5, _ => cov_mono sub44 cov44_06
  | 6, _ => cov_mono sub44 cov44_07
  | 7, _ => cov_mono sub44 cov44_08
  | n + 8, h => absurd h (by simp [tySize])

theorem node036 :
    Cov 8 ((TyL 8).drop 4) 6 [((0, true, true), 1), ((1, true, false), 1)] (data.map (·.1)) :=
  cov_split (1, true, true) rfl fun j hj => match j, hj with
  | 0, _ => cov_mono sub45 cov45_00
  | 1, _ => cov_mono sub45 cov45_01
  | 2, _ => cov_mono sub45 cov45_02
  | 3, _ => cov_mono sub45 cov45_03
  | 4, _ => cov_mono sub45 cov45_04
  | 5, _ => cov_mono sub45 cov45_05
  | 6, _ => cov_mono sub45 cov45_06
  | n + 7, h => absurd h (by simp [tySize])

theorem node037 :
    Cov 8 ((TyL 8).drop 3) 7 [((0, true, true), 1)] (data.map (·.1)) :=
  cov_split (1, true, false) rfl fun j hj => match j, hj with
  | 0, _ => node035
  | 1, _ => node036
  | 2, _ => cov_mono sub46 cov46_00
  | 3, _ => cov_mono sub46 cov46_01
  | 4, _ => cov_mono sub46 cov46_02
  | 5, _ => cov_mono sub46 cov46_03
  | 6, _ => cov_mono sub46 cov46_04
  | 7, _ => cov_mono sub46 cov46_05
  | n + 8, h => absurd h (by simp [tySize])

theorem node038 :
    Cov 8 ((TyL 8).drop 4) 6 [((0, true, true), 1), ((1, false, true), 1)] (data.map (·.1)) :=
  cov_split (1, true, true) rfl fun j hj => match j, hj with
  | 0, _ => cov_mono sub47 cov47_00
  | 1, _ => cov_mono sub47 cov47_01
  | 2, _ => cov_mono sub47 cov47_02
  | 3, _ => cov_mono sub47 cov47_03
  | 4, _ => cov_mono sub47 cov47_04
  | 5, _ => cov_mono sub47 cov47_05
  | 6, _ => cov_mono sub47 cov47_06
  | n + 7, h => absurd h (by simp [tySize])

theorem node039 :
    Cov 8 ((TyL 8).drop 3) 6 [((0, true, true), 1), ((1, false, true), 1)] (data.map (·.1)) :=
  cov_split (1, true, false) rfl fun j hj => match j, hj with
  | 0, _ => node038
  | 1, _ => cov_mono sub48 cov48_00
  | 2, _ => cov_mono sub48 cov48_01
  | 3, _ => cov_mono sub48 cov48_02
  | 4, _ => cov_mono sub48 cov48_03
  | 5, _ => cov_mono sub48 cov48_04
  | 6, _ => cov_mono sub48 cov48_05
  | n + 7, h => absurd h (by simp [tySize])

theorem node040 :
    Cov 8 ((TyL 8).drop 3) 5 [((0, true, true), 1), ((1, false, true), 2)] (data.map (·.1)) :=
  cov_split (1, true, false) rfl fun j hj => match j, hj with
  | 0, _ => cov_mono sub49 cov49_00
  | 1, _ => cov_mono sub49 cov49_01
  | 2, _ => cov_mono sub49 cov49_02
  | 3, _ => cov_mono sub49 cov49_03
  | 4, _ => cov_mono sub49 cov49_04
  | 5, _ => cov_mono sub49 cov49_05
  | n + 6, h => absurd h (by simp [tySize])

theorem node041 :
    Cov 8 ((TyL 8).drop 2) 7 [((0, true, true), 1)] (data.map (·.1)) :=
  cov_split (1, false, true) rfl fun j hj => match j, hj with
  | 0, _ => node037
  | 1, _ => node039
  | 2, _ => node040
  | 3, _ => cov_mono sub50 cov50_00
  | 4, _ => cov_mono sub50 cov50_01
  | 5, _ => cov_mono sub50 cov50_02
  | 6, _ => cov_mono sub50 cov50_03
  | 7, _ => cov_mono sub50 cov50_04
  | n + 8, h => absurd h (by simp [tySize])

theorem node042 :
    Cov 8 ((TyL 8).drop 4) 6 [((0, true, true), 1), ((1, false, false), 1)] (data.map (·.1)) :=
  cov_split (1, true, true) rfl fun j hj => match j, hj with
  | 0, _ => cov_mono sub51 cov51_00
  | 1, _ => cov_mono sub52 cov52_00
  | 2, _ => cov_mono sub52 cov52_01
  | 3, _ => cov_mono sub52 cov52_02
  | 4, _ => cov_mono sub52 cov52_03
  | 5, _ => cov_mono sub52 cov52_04
  | 6, _ => cov_mono sub52 cov52_05
  | n + 7, h => absurd h (by simp [tySize])

theorem node043 :
    Cov 8 ((TyL 8).drop 3) 6 [((0, true, true), 1), ((1, false, false), 1)] (data.map (·.1)) :=
  cov_split (1, true, false) rfl fun j hj => match j, hj with
  | 0, _ => node042
  | 1, _ => cov_mono sub52 cov52_06
  | 2, _ => cov_mono sub53 cov53_00
  | 3, _ => cov_mono sub53 cov53_01
  | 4, _ => cov_mono sub53 cov53_02
  | 5, _ => cov_mono sub53 cov53_03
  | 6, _ => cov_mono sub53 cov53_04
  | n + 7, h => absurd h (by simp [tySize])

theorem node044 :
    Cov 8 ((TyL 8).drop 3) 5 [((0, true, true), 1), ((1, false, false), 1), ((1, false, true), 1)]
    (data.map (·.1)) :=
  cov_split (1, true, false) rfl fun j hj => match j, hj with
  | 0, _ => cov_mono sub54 cov54_00
  | 1, _ => cov_mono sub54 cov54_01
  | 2, _ => cov_mono sub55 cov55_00
  | 3, _ => cov_mono sub55 cov55_01
  | 4, _ => cov_mono sub55 cov55_02
  | 5, _ => cov_mono sub55 cov55_03
  | n + 6, h => absurd h (by simp [tySize])

theorem node045 :
    Cov 8 ((TyL 8).drop 2) 6 [((0, true, true), 1), ((1, false, false), 1)] (data.map (·.1)) :=
  cov_split (1, false, true) rfl fun j hj => match j, hj with
  | 0, _ => node043
  | 1, _ => node044
  | 2, _ => cov_mono sub55 cov55_04
  | 3, _ => cov_mono sub56 cov56_00
  | 4, _ => cov_mono sub56 cov56_01
  | 5, _ => cov_mono sub56 cov56_02
  | 6, _ => cov_mono sub56 cov56_03
  | n + 7, h => absurd h (by simp [tySize])

theorem node046 :
    Cov 8 ((TyL 8).drop 3) 5 [((0, true, true), 1), ((1, false, false), 2)] (data.map (·.1)) :=
  cov_split (1, true, false) rfl fun j hj => match j, hj with
  | 0, _ => cov_mono sub57 cov57_00
  | 1, _ => cov_mono sub58 cov58_00
  | 2, _ => cov_mono sub58 cov58_01
  | 3, _ => cov_mono sub58 cov58_02
  | 4, _ => cov_mono sub58 cov58_03
  | 5, _ => cov_mono sub58 cov58_04
  | n + 6, h => absurd h (by simp [tySize])

theorem node047 :
    Cov 8 ((TyL 8).drop 2) 5 [((0, true, true), 1), ((1, false, false), 2)] (data.map (·.1)) :=
  cov_split (1, false, true) rfl fun j hj => match j, hj with
  | 0, _ => node046
  | 1, _ => cov_mono sub59 cov59_00
  | 2, _ => cov_mono sub60 cov60_00
  | 3, _ => cov_mono sub60 cov60_01
  | 4, _ => cov_mono sub60 cov60_02
  | 5, _ => cov_mono sub60 cov60_03
  | n + 6, h => absurd h (by simp [tySize])

theorem node048 :
    Cov 8 ((TyL 8).drop 2) 4 [((0, true, true), 1), ((1, false, false), 3)] (data.map (·.1)) :=
  cov_split (1, false, true) rfl fun j hj => match j, hj with
  | 0, _ => cov_mono sub61 cov61_00
  | 1, _ => cov_mono sub62 cov62_00
  | 2, _ => cov_mono sub62 cov62_01
  | 3, _ => cov_mono sub62 cov62_02
  | 4, _ => cov_mono sub62 cov62_03
  | n + 5, h => absurd h (by simp [tySize])

theorem node049 :
    Cov 8 ((TyL 8).drop 1) 7 [((0, true, true), 1)] (data.map (·.1)) :=
  cov_split (1, false, false) rfl fun j hj => match j, hj with
  | 0, _ => node041
  | 1, _ => node045
  | 2, _ => node047
  | 3, _ => node048
  | 4, _ => cov_mono sub63 cov63_00
  | 5, _ => cov_mono sub63 cov63_01
  | 6, _ => cov_mono sub63 cov63_02
  | 7, _ => cov_mono sub63 cov63_03
  | n + 8, h => absurd h (by simp [tySize])

theorem node050 :
    Cov 8 ((TyL 8).drop 4) 6 [((0, true, true), 2)] (data.map (·.1)) :=
  cov_split (1, true, true) rfl fun j hj => match j, hj with
  | 0, _ => cov_mono sub64 cov64_00
  | 1, _ => cov_mono sub64 cov64_01
  | 2, _ => cov_mono sub64 cov64_02
  | 3, _ => cov_mono sub64 cov64_03
  | 4, _ => cov_mono sub64 cov64_04
  | 5, _ => cov_mono sub64 cov64_05
  | 6, _ => cov_mono sub64 cov64_06
  | n + 7, h => absurd h (by simp [tySize])

theorem node051 :
    Cov 8 ((TyL 8).drop 3) 6 [((0, true, true), 2)] (data.map (·.1)) :=
  cov_split (1, true, false) rfl fun j hj => match j, hj with
  | 0, _ => node050
  | 1, _ => cov_mono sub65 cov65_00
  | 2, _ => cov_mono sub65 cov65_01
  | 3, _ => cov_mono sub65 cov65_02
  | 4, _ => cov_mono sub65 cov65_03
  | 5, _ => cov_mono sub65 cov65_04
  | 6, _ => cov_mono sub65 cov65_05
  | n + 7, h => absurd h (by simp [tySize])

theorem node052 :
    Cov 8 ((TyL 8).drop 3) 5 [((0, true, true), 2), ((1, false, true), 1)] (data.map (·.1)) :=
  cov_split (1, true, false) rfl fun j hj => match j, hj with
  | 0, _ => cov_mono sub66 cov66_00
  | 1, _ => cov_mono sub66 cov66_01
  | 2, _ => cov_mono sub66 cov66_02
  | 3, _ => cov_mono sub66 cov66_03
  | 4, _ => cov_mono sub66 cov66_04
  | 5, _ => cov_mono sub66 cov66_05
  | n + 6, h => absurd h (by simp [tySize])

theorem node053 :
    Cov 8 ((TyL 8).drop 2) 6 [((0, true, true), 2)] (data.map (·.1)) :=
  cov_split (1, false, true) rfl fun j hj => match j, hj with
  | 0, _ => node051
  | 1, _ => node052
  | 2, _ => cov_mono sub67 cov67_00
  | 3, _ => cov_mono sub67 cov67_01
  | 4, _ => cov_mono sub67 cov67_02
  | 5, _ => cov_mono sub67 cov67_03
  | 6, _ => cov_mono sub67 cov67_04
  | n + 7, h => absurd h (by simp [tySize])

theorem node054 :
    Cov 8 ((TyL 8).drop 3) 5 [((0, true, true), 2), ((1, false, false), 1)] (data.map (·.1)) :=
  cov_split (1, true, false) rfl fun j hj => match j, hj with
  | 0, _ => cov_mono sub68 cov68_00
  | 1, _ => cov_mono sub68 cov68_01
  | 2, _ => cov_mono sub69 cov69_00
  | 3, _ => cov_mono sub69 cov69_01
  | 4, _ => cov_mono sub69 cov69_02
  | 5, _ => cov_mono sub69 cov69_03
  | n + 6, h => absurd h (by simp [tySize])

theorem node055 :
    Cov 8 ((TyL 8).drop 2) 5 [((0, true, true), 2), ((1, false, false), 1)] (data.map (·.1)) :=
  cov_split (1, false, true) rfl fun j hj => match j, hj with
  | 0, _ => node054
  | 1, _ => cov_mono sub69 cov69_04
  | 2, _ => cov_mono sub70 cov70_00
  | 3, _ => cov_mono sub70 cov70_01
  | 4, _ => cov_mono sub70 cov70_02
  | 5, _ => cov_mono sub70 cov70_03
  | n + 6, h => absurd h (by simp [tySize])

theorem node056 :
    Cov 8 ((TyL 8).drop 2) 4 [((0, true, true), 2), ((1, false, false), 2)] (data.map (·.1)) :=
  cov_split (1, false, true) rfl fun j hj => match j, hj with
  | 0, _ => cov_mono sub71 cov71_00
  | 1, _ => cov_mono sub72 cov72_00
  | 2, _ => cov_mono sub72 cov72_01
  | 3, _ => cov_mono sub72 cov72_02
  | 4, _ => cov_mono sub72 cov72_03
  | n + 5, h => absurd h (by simp [tySize])

theorem node057 :
    Cov 8 ((TyL 8).drop 1) 6 [((0, true, true), 2)] (data.map (·.1)) :=
  cov_split (1, false, false) rfl fun j hj => match j, hj with
  | 0, _ => node053
  | 1, _ => node055
  | 2, _ => node056
  | 3, _ => cov_mono sub73 cov73_00
  | 4, _ => cov_mono sub73 cov73_01
  | 5, _ => cov_mono sub73 cov73_02
  | 6, _ => cov_mono sub73 cov73_03
  | n + 7, h => absurd h (by simp [tySize])

theorem node058 :
    Cov 8 ((TyL 8).drop 3) 5 [((0, true, true), 3)] (data.map (·.1)) :=
  cov_split (1, true, false) rfl fun j hj => match j, hj with
  | 0, _ => cov_mono sub74 cov74_00
  | 1, _ => cov_mono sub74 cov74_01
  | 2, _ => cov_mono sub74 cov74_02
  | 3, _ => cov_mono sub74 cov74_03
  | 4, _ => cov_mono sub74 cov74_04
  | 5, _ => cov_mono sub74 cov74_05
  | n + 6, h => absurd h (by simp [tySize])

theorem node059 :
    Cov 8 ((TyL 8).drop 2) 5 [((0, true, true), 3)] (data.map (·.1)) :=
  cov_split (1, false, true) rfl fun j hj => match j, hj with
  | 0, _ => node058
  | 1, _ => cov_mono sub75 cov75_00
  | 2, _ => cov_mono sub75 cov75_01
  | 3, _ => cov_mono sub75 cov75_02
  | 4, _ => cov_mono sub75 cov75_03
  | 5, _ => cov_mono sub75 cov75_04
  | n + 6, h => absurd h (by simp [tySize])

theorem node060 :
    Cov 8 ((TyL 8).drop 2) 4 [((0, true, true), 3), ((1, false, false), 1)] (data.map (·.1)) :=
  cov_split (1, false, true) rfl fun j hj => match j, hj with
  | 0, _ => cov_mono sub76 cov76_00
  | 1, _ => cov_mono sub76 cov76_01
  | 2, _ => cov_mono sub76 cov76_02
  | 3, _ => cov_mono sub77 cov77_00
  | 4, _ => cov_mono sub77 cov77_01
  | n + 5, h => absurd h (by simp [tySize])

theorem node061 :
    Cov 8 ((TyL 8).drop 1) 5 [((0, true, true), 3)] (data.map (·.1)) :=
  cov_split (1, false, false) rfl fun j hj => match j, hj with
  | 0, _ => node059
  | 1, _ => node060
  | 2, _ => cov_mono sub77 cov77_02
  | 3, _ => cov_mono sub77 cov77_03
  | 4, _ => cov_mono sub77 cov77_04
  | 5, _ => cov_mono sub77 cov77_05
  | n + 6, h => absurd h (by simp [tySize])

theorem node062 :
    Cov 8 ((TyL 8).drop 2) 4 [((0, true, true), 4)] (data.map (·.1)) :=
  cov_split (1, false, true) rfl fun j hj => match j, hj with
  | 0, _ => cov_mono sub78 cov78_00
  | 1, _ => cov_mono sub78 cov78_01
  | 2, _ => cov_mono sub78 cov78_02
  | 3, _ => cov_mono sub78 cov78_03
  | 4, _ => cov_mono sub78 cov78_04
  | n + 5, h => absurd h (by simp [tySize])

theorem node063 :
    Cov 8 ((TyL 8).drop 1) 4 [((0, true, true), 4)] (data.map (·.1)) :=
  cov_split (1, false, false) rfl fun j hj => match j, hj with
  | 0, _ => node062
  | 1, _ => cov_mono sub79 cov79_00
  | 2, _ => cov_mono sub79 cov79_01
  | 3, _ => cov_mono sub79 cov79_02
  | 4, _ => cov_mono sub79 cov79_03
  | n + 5, h => absurd h (by simp [tySize])

theorem node064 :
    Cov 8 ((TyL 8).drop 0) 8 ([] : SType) (data.map (·.1)) :=
  cov_split (0, true, true) rfl fun j hj => match j, hj with
  | 0, _ => node033
  | 1, _ => node049
  | 2, _ => node057
  | 3, _ => node061
  | 4, _ => node063
  | 5, _ => cov_mono sub80 cov80_00
  | 6, _ => cov_mono sub80 cov80_01
  | 7, _ => cov_mono sub80 cov80_02
  | 8, _ => cov_mono sub80 cov80_03
  | n + 9, h => absurd h (by simp [tySize])

theorem cov : Cov 8 ((TyL 8).drop 0) 8 [] (data.map (·.1)) := node064

end Outerplanar.Wecc.P1K8

namespace Outerplanar.Wecc

/-- **Proposition P1c, `k = 8`.** -/
theorem chainSI_8 : ChainSI 8 0 (rho 8 ^ 2 * (1 + eps0 8)) := by
  have e : rho 8 ^ 2 * (1 + eps0 8) = ((11809 : ℕ) : ℝ) / (8640 : ℕ) := by
    norm_num [rho, eps0]
  rw [e]
  exact chainSI_of_data (by norm_num) (by norm_num) (by norm_num) P1K8.data P1K8.cov
    P1K8.ok

end Outerplanar.Wecc
