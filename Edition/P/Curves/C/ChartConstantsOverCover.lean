/- Reading edition
Uses a finite atlas cover of the family to choose chart constants on each piece, deriving
a uniform statement from the per chart bounds.
-/

import P.Curves.L.LogHeightEstimateAssembly

namespace ArithmeticCore.SmoothCurveData.MainAssembly
open CategoryTheory AlgebraicGeometry Module Height WeightedCopyFamily

theorem chart_constants_over_cover : GlobalHeightFromBasicOpens := by
  intro Γ hGammaAux Φ n N f hfProp
  obtain ⟨ν, P, cover⟩ := Γ.atlas2 Φ.toNodalFamily2
  choose c hc using fun j l => hGammaAux Φ (P j).toGaussianRayAgreement ((P j).u l) n N f hfProp
  refine ⟨∑ j, ∑ l, c j l, fun E L _ _ _ _ q W p z G a α hAlphaProp pl _ val => ?_⟩
  obtain ⟨j, m⟩ := TopologicalSpace.Opens.mem_iSup.1 (cover.ge (Set.mem_univ (pointImage q)))
  have e : Φ.π (pointImage q) = pointImage (p 0 ≫ Φ.π) :=
    (congrArg pointImage hAlphaProp.generic2.1).trans (congrArg (p 0 ≫ Φ.π) (Subsingleton.elim (α := Spec (.of E)) _ _))
  obtain ⟨g, hgSpec, b⟩ := ((P j).smooth _ ((P j).le m)).1 (e.symm ▸ hAlphaProp.generic2.2.2.2)
  obtain ⟨φ, hφ⟩ := ((Γ.residueLift4 _ (P j).U L).1 q).1 m
  let ψ : (P j).B →+* L := φ
  have k : ψ (algebraMap (P j).A (P j).B g) ≠ 0 :=
    (hφ _).2.2 ((Scheme.basicOpen_appLE Φ.π _ _ (P j).le g).ge ⟨m, b⟩)
  rw [(P j).eq' g hgSpec, map_sum] at k
  obtain ⟨l, -, k⟩ := Finset.exists_ne_zero_of_sum_ne_zero k
  rw [map_mul] at k
  exact (hc j l E L q W p z G a α hAlphaProp pl ((hφ _).2.1 (right_ne_zero_of_mul k)) val).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.2 ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)).trans (Finset.single_le_sum
      (f := fun j => ∑ l, c j l) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)))) (add_nonneg (add_nonneg (Finset.sum_nonneg
        fun _ _ => zero_le_logHeight₁ _) (Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _)) (Nat.cast_nonneg _)))

end ArithmeticCore.SmoothCurveData.MainAssembly
