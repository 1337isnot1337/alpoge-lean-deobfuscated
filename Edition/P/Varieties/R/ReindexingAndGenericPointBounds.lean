/- Reading edition
Reindexes transcendence bases and their dual derivations, relates generic sequences to
points of generated ideals and combines directional and integrality hypotheses for a
further bound.
-/

import P.Varieties.D.DirectionsIncludedBundle
import P.Varieties.H.HomogeneousChartRepresentatives
set_option autoImplicit false

namespace ProjectiveVarieties2
open MvPolynomial SmoothHypersurfaces2
namespace GenericPointBounds
variable {k K σ τ : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] (ε : τ ≃ σ) {D : σ → Derivation k K K}

theorem homogeneousCoefficients_comp_equiv {z : σ → K} (h : UniformBounds2.TranscendenceBasisWithDualDerivations z D) : UniformBounds2.TranscendenceBasisWithDualDerivations (z ∘ ε) (D ∘ ε) :=
  ⟨h.fg, (isTranscendenceBasis_equiv ε).2 h.tb, fun a b => (h.dual (ε a) (ε b)).trans (if_congr ε.apply_eq_iff_eq rfl rfl)⟩

theorem taggedIndex_const_one_transfer {m : ℕ} {g : K} (h : UniformBounds2.TaggedIndex D m (fun _ => 1) g) : UniformBounds2.TaggedIndex (D ∘ ε) m (fun _ => 1) g := fun O o => by
  obtain ⟨u, a, b⟩ := h O o
  have e : DerivationHeights.Frame2.J.map_log_jacobian_det (D ∘ ε) (u ∘ ε) = DerivationHeights.Frame2.J.map_log_jacobian_det D u := Matrix.det_submatrix_equiv_self ε (Matrix.of fun a b => D a (u b))
  exact ⟨u ∘ ε, fun i => a _, by rw [e]; exact b⟩

theorem on {N d : ℕ} {J : Type} {G : J → Poly2 N k} {x : Fin N → K} (hG : ∀ j, (G j).IsHomogeneous d) (h : IsGenericPoint4 G x) : On2 (gen G) (algebraMap k K) x := by
  have le : gen G ≤ RingHom.ker (aeval x : Poly2 N k →ₐ[k] K) := Ideal.span_le.2 (by
    rintro _ ⟨j, rfl⟩
    exact (h.2 _ d (hG j)).1 fun _ => ⟨0, Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)⟩)
  exact ⟨h.1, fun f m => le m⟩
end GenericPointBounds
open GenericPointBounds

theorem bound_of_directions_and_integrality : DirectionsIncluded → UniformBoundInputs → SmoothImpliesNormal → AffineChartSmooth → Integral → SectionsRealizePolynomials := by
  intro o _ hCount cs int N n d E R J _ _ _ _ _ G l S x D hG pt a b e γ a0 prodB chart can
  obtain ⟨e₀, u, u0, hu⟩ := o.reg N E J G (fun _ => d) hG
  have hGen : IsRegularFrom e₀ (gen (quarterMin (RingHom.id E) G)) := hu E (RingHom.id E) u0
  rw [show quarterMin (RingHom.id E) G = G from _root_.funext fun j => map_id (G j)] at hGen
  refine ⟨e₀, fun k hk g hg => ?_⟩
  have hRel : UniformBounds2.TranscendenceBasisWithDualDerivations (Sum.elim Empty.elim fun u : Unit × Fin n => x (S u.2)) (D ∘ emptySumUnitProdFinEquiv n) := by
    have := homogeneousCoefficients_comp_equiv (emptySumUnitProdFinEquiv n) pt.frame
    rwa [show (x ∘ S) ∘ emptySumUnitProdFinEquiv n = Sum.elim Empty.elim fun u : Unit × Fin n => x (S u.2) from _root_.funext (by rintro (⟨⟨⟩⟩ | _); rfl)] at this
  have top : IntermediateField.adjoin E (Set.range (Fin.elim0 : Fin 0 → R) ∪ Set.range fun u : Unit × Fin N => x u.2) = ⊤ :=
    top_le_iff.1 (pt.top.ge.trans (IntermediateField.adjoin.mono _ _ _ (by
      rintro _ ⟨i, rfl⟩
      exact .inr ⟨((), i), rfl⟩)))
  obtain ⟨t, P, hP⟩ := exists_homogeneous_representatives_of_mem_adjoin (E := E) (x := x) (z := g * aeval x (diagonalChartPolynomial γ l S) ^ k) (k := b * k) fun l' n0 => by
    have := rescaleUnit pt.one pt.top n0
    have s : Algebra.Smooth E (Algebra.adjoin E (Set.range fun i => x i / x l')) := cs N _ d E R J G x l' hG chart pt.exists_generic_point4 n0
    have := hCount E (Algebra.adjoin E (Set.range fun i => x i / x l'))
    refine mem_hom_iff_intertwines _ fun O hO => mem_of_pow_mem7 O a0 ?_
    have q := int N n d a b e 0 (a * k) E E R J Empty Unit (algebraMap E R) G γ l S Empty.elim Fin.elim0 (fun _ => x) (D ∘ emptySumUnitProdFinEquiv n) g hG can
      (fun _ => ⟨on hG pt.exists_generic_point4, pt.one⟩) (fun c => Subalgebra.algebraMap_mem _ c) (fun i => i.elim0) top hRel (taggedIndex_const_one_transfer (emptySumUnitProdFinEquiv n) hg) O (fun _ => l')
      (fun c => hO _ (Subalgebra.algebraMap_mem _ c)) (fun i => i.elim0) fun _ => ⟨n0, fun j => hO _ (Algebra.subset_adjoin ⟨j, rfl⟩)⟩
    rw [Fintype.prod_unique, ← aeval_def] at q
    rw [mul_div_assoc, pow_mul, ← div_pow, mul_pow, ← pow_mul, mul_comm k a]
    exact q
  obtain ⟨f, f1, f2⟩ := (hGen (b * k) (hk.le.trans (Nat.le_mul_of_pos_left k prodB))).2 t P (fun i => (hP i).1) fun i j =>
    (pt.exists_generic_point4.2 _ _ (((isHomogeneous_X_pow j t).mul (hP i).1).sub ((isHomogeneous_X_pow i t).mul (hP j).1))).2 (by
      rw [map_sub, map_mul, map_mul, map_pow, map_pow, aeval_X, aeval_X, (hP i).2, (hP j).2]
      ring)
  refine ⟨f, f1, ?_⟩
  have z := (pt.exists_generic_point4.2 _ _ ((hP l).1.sub ((isHomogeneous_X_pow l t).mul f1))).1 (f2 l)
  rw [map_sub, map_mul, map_pow, aeval_X, (hP l).2, pt.one, one_pow, one_mul, one_mul] at z
  exact (sub_eq_zero.1 z).symm

end ProjectiveVarieties2
