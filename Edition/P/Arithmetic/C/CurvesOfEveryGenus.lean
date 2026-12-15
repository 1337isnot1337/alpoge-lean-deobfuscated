/- Reading edition
Constructs, for each genus g, a curve model using the coprime exponents 2g+1 and 2g+2,
assembling earlier genus and derivation facts into an existence statement.
-/

import P.Arithmetic.R.RegularDerivationLiftSpace

namespace ArithmeticCore.ValuedFunctionFields.curve2

open ArithmeticCore.ValuedFunctionFields RegularDerivationLifts

theorem curve_of_each_genus_exists : NondegenerateFrameStep := by
  intro hL hP hD hS g hg
  have hcop : (2 * g + 1).Coprime (2 * g + 2) := by
    rw [show 2 * g + 2 = 1 + (2 * g + 1) by ring]
    exact Nat.coprime_add_self_right.mpr (Nat.coprime_one_right _)
  obtain ⟨Ω, F, _, _, _, _, _, c, x, y, P, s, hLabelBound, hgen, hTraceHeight, hs, halg⟩ :=
    hS g (2 * g + 1) (2 * g + 2) (by omega) (by omega) hcop (by
      rw [show 2 * g + 1 - 1 = 2 * g by omega, show 2 * g + 2 - 1 = 2 * g + 1 by omega]
      nlinarith)
  have hx0 : ∀ e : Ω, x ≠ algebraMap Ω F e := by
    intro e he
    have h1 := hLabelBound.pole.1
    by_cases he0 : e = 0
    · rw [he, he0, map_zero, P.valuation_order_zero] at h1
      omega
    · rw [he, hL.valZero Ω F P e he0] at h1
      omega
  obtain ⟨D, hDSpec⟩ := hL.valMul2 Ω F x hx0
  let X : Frame Ω F := ⟨x, D, hDSpec⟩
  obtain ⟨θ, hThetaMem, hThetaSpec, -, -⟩ := (hP Ω F X).2
  obtain ⟨hFinrankEq, hDomainSpec⟩ := complexDerivations_finrank_eq_trdeg hD Ω hTraceHeight
  obtain ⟨hDimEq, hLabelSpec⟩ := regular_space_finrank_bound hL hP hD X rfl hLabelBound hcop (by omega) (by omega)
    (by omega) (by omega) halg
  have hThetaAux := finrank_ker_add_finrank_le_regular_lifts hL hP X θ hThetaSpec
  have hFrameAux := finrank_quadratic_eq hL X
  have : FiniteDimensional Ω (X.R 2 0) := hL.finiteDim Ω F _
  have hrn := LinearMap.finrank_range_add_finrank_ker (θ.domRestrict (complexDerivations Ω))
  have hle : Module.finrank Ω (LinearMap.range (θ.domRestrict (complexDerivations Ω))) ≤
      Module.finrank Ω (X.R 2 0) :=
    (Submodule.finrank_le _).trans (Subspace.dual_finrank_eq).le
  have hDualFinrank := Subspace.dual_finrank_eq (K := Ω) (V := X.R 2 0)
  have hGenusEq : genus2 Ω F = g := by
    omega
  have htop : LinearMap.range (θ.domRestrict (complexDerivations Ω)) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [hDualFinrank]
    omega
  refine ⟨Ω, F, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, X, s,
    hGenusEq, hTraceHeight, ?_⟩
  intro q hq hqProp
  by_contra hqNe17
  have hSubNe : (⟨q, hq⟩ : X.R 2 0) ≠ 0 := fun h => hqNe17 (congrArg Subtype.val h)
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual Ω (X.R 2 0), φ ⟨q, hq⟩ ≠ 0 := by
    by_contra h
    exact hSubNe ((Module.forall_dual_apply_eq_zero_iff Ω _).mp fun φ => by_contra fun h' => h ⟨φ, h'⟩)
  obtain ⟨d, hd⟩ : φ ∈ LinearMap.range (θ.domRestrict (complexDerivations Ω)) := htop ▸ Submodule.mem_top
  obtain ⟨hlift, -⟩ := lift_spec2 hP X ((d : Derivation ℤ Ω Ω), 0)
  have h1 := hqProp d _ d.2 hlift
  rw [hThetaMem d _ hlift ⟨q, hq⟩] at h1
  apply hφ
  rw [← hd]
  exact h1

end ArithmeticCore.ValuedFunctionFields.curve2
