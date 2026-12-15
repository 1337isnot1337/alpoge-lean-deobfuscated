/- Reading edition
Derives that a Galois-twisted transition matrix between equivalent integral forms is
scalar, from the statement that matrices congruent to identity with scalar powers are
scalar.
-/

import P.Varieties.H.HypothesisPackagesAndMainAssembly
import P.Varieties.G.GaloisTwistedMatrixScalars
set_option autoImplicit false

namespace ProjectiveVarieties2.D
open MvPolynomial SmoothHypersurfaces2.MatrixCocycleDescent Matrix
attribute [local irreducible] multiDegreeSupport linearSubst4 ofCoeffs2

theorem galois_cocycle_scalar_of_congruent_root : CoreHypotheses → congruentRootIsScalar → galoisCocycleScalar := by
  intro o hOrder s N n d a b K Ω _ _ _ _ _ T F F' g O σ e a0 f f' eg hT I hOrdBound ord
  have := IsAlgClosure.isAlgClosed (R := K) (K := Ω)
  have := GaloisTwistScalars.isAlgClosed_residueField2 O
  have up : ∀ G : MultiForm s N K, IsEverywhereIntegralForm n d a b T G → ∃ (u : Kˣ) (p : GL (Fin N) Ω), galoisActionGL σ p = p ∧ IsMultihomogeneous d (C (algebraMap K Ω u) * linearSubst4 p.val (map (algebraMap K Ω) G)) ∧
      HasGoodModelAt n d a b O (C (algebraMap K Ω u) * linearSubst4 p.val (map (algebraMap K Ω) G)) := fun G k => by
    obtain ⟨u, γ, q⟩ := k.2 (O.comap (algebraMap K Ω)) hT
    have m := (((o.combineInputs s N n d a b K _).1 (((o.combineInputs s N n d a b K G).1 k.1).1 γ).1).2.1 u).1.isMultihomogeneous_action
    have e1 : map (algebraMap K Ω) (C (u : K) * linearSubst4 γ.val G) = C (algebraMap K Ω u) * linearSubst4 (GeneralLinearGroup.map (algebraMap K Ω) γ).val (map (algebraMap K Ω) G) := by
      rw [map_mul, map_C, ((o.linearSubst4 s N K G).2.2.2.2.2.1 Ω (algebraMap K Ω)).1]
      rfl
    refine ⟨u, GeneralLinearGroup.map (algebraMap K Ω) γ, Units.ext (Matrix.ext fun i j => σ.commutes _), ?_⟩
    rw [← e1]
    exact ⟨((o.linearSubst4 s N K _).2.2.2.2.2.1 Ω (algebraMap K Ω)).2.2.2.2 d m, ((o.pointCriterion s N n d a b K _ _ m).2.2 q).2.2 Ω O rfl⟩
  obtain ⟨u, p, sp, m, q⟩ := up F f
  obtain ⟨u', p', hDegreePos, m', q'⟩ := up F' f'
  have hDegPos : 0 < (s + 1) * d := Nat.mul_pos s.succ_pos f.1.pos
  obtain ⟨l, hLPow⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K Ω (u' / u)) hDegPos
  have hLNe : l ≠ 0 := ne_zero_pow hDegPos.ne' (hLPow.trans_ne ((_root_.map_ne_zero _).2 (div_ne_zero u'.ne_zero u.ne_zero)))
  obtain ⟨h, h1, h2⟩ := GaloisTwistScalars.exists_GL_smul (p⁻¹ * g * p') hLNe
  refine GaloisTwistScalars.galois_twist_scalar2 (fun A c => hOrder N e Ω O A c hOrdBound) I hLNe hDegPos.ne' hLPow sp hDegreePos h1 h2 ((o.separationCriterion s N n d a b Ω O _ 1 h a0 f.1.pos m q ?_).2 rfl) ord
  rw [Units.val_one, map_one, one_mul, h1, ((o.linearSubst4 s N Ω _).2.2.2.1 d m).2.1, (o.linearSubst4 s N Ω _).2.2.1, (o.linearSubst4 s N Ω _).2.1, ← Units.val_mul, mul_assoc p⁻¹, mul_inv_cancel_left,
    Units.val_mul, ← (o.linearSubst4 s N Ω _).2.1, ← eg, ← mul_assoc, ← map_mul, hLPow, ← map_mul, div_mul_cancel₀ _ u.ne_zero]
  exact ((o.pointCriterion s N n d a b Ω O _ m').2.2 q').1

end ProjectiveVarieties2.D
