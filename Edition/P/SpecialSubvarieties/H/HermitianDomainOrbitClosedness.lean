/- Reading edition
Relates sets cut out by bounded-degree equations to closed sets, characterizes equivalence
of points under arithmetic group actions, and shows that each form lies in some
degree-bounded form family.
-/

import P.SpecialSubvarieties.S.SymplecticGrowthComponentBounds
import P.SpecialSubvarieties.A.AckermannGrowthIterateBounds
import P.SpecialPoints.O.OptimalSubvarietyPullbackTransfer
import P.AdditionalResults.E.EffectiveIrreducibleComponentBounds
import P.Shimura.A.ArithmeticActionOnHermitianDomain
import P.MixedShimura.P.ProjectiveClosedSetTransfer

set_option autoImplicit false
noncomputable section
namespace ShimuraComponentBounds.FinitenessStatement
open Matrix PureShimura2 MixedShimura3 Set MvPolynomial
open MixedShimura2.ProjectiveTransfer (closed_subset_ambient mem_closed_of_proportional proportional_refl closed_of_separating_functions exists_separator_of_closed)
open PureShimuraBounds2.B.OptimalityTransfer (restrictedPreimage first_joint_of_inputs)
open GrowthBounds (IsCutOutByHomogeneousEquations CoordDual Le cross_layer_cons_zero)
open ZilberPink3.A (degree_bound_mono defined_by_inter hShiftPartition levelStepCount)
open Siegel2.F (coordForm)

section
variable {P κ : Type} {X Y : Set P} {θ : P → κ → ℂ} {b : ℕ}
theorem closed_of_cutOut (h : IsCutOutByHomogeneousEquations X θ univ b Y) : Siegel2.F.Closed2 X (coordForm θ) Y := by
  obtain ⟨𝒢, a, rfl⟩ := h
  exact ⟨(fun P τ => eval (θ τ) P) '' 𝒢, image_subset_iff.2 fun P m => let ⟨⟨k, _, u⟩, v⟩ := a P m; ⟨k, P, u, v, rfl⟩,
    Set.ext fun σ => and_congr_right fun _ => by rw [forall_mem_image]⟩
theorem exists_cutOut_of_closed (no : Siegel2.F.NoetherianClosedSystem X (coordForm θ)) (h : Siegel2.F.Closed2 X (coordForm θ) Y) : ∃ b, IsCutOutByHomogeneousEquations X θ univ b Y := by
  obtain ⟨Z, ⟨⟨b, c⟩, l⟩, m⟩ := no.wf {Z | (∃ b, IsCutOutByHomogeneousEquations X θ univ b Z) ∧ Y ⊆ Z} ⟨X, ⟨0, ∅, by simp, by simp⟩, closed_subset_ambient h⟩
    fun Z z => z.1.elim fun _ => closed_of_cutOut
  refine ⟨b, (l.antisymm fun σ u => by_contra fun n => ?_) ▸ c⟩
  obtain ⟨_, ⟨e, Q, p, q, rfl⟩, w, v⟩ := exists_separator_of_closed h (closed_subset_ambient (closed_of_cutOut c) u) n
  have k : IsCutOutByHomogeneousEquations X θ univ (max b e) {τ ∈ X | ∀ P ∈ ({Q} : Set _), eval (θ τ) P = 0} :=
    ⟨{Q}, by rintro _ rfl; exact ⟨⟨e, le_max_right b e, p⟩, q⟩, rfl⟩
  exact v ((m ⟨⟨_, defined_by_inter (degree_bound_mono c (le_max_left b e)) k⟩, fun x y => ⟨l y, closed_subset_ambient h y, by rintro _ rfl; exact w x y⟩⟩
    inter_subset_left u).2.2 Q rfl)
end

variable {n δ : ℕ} {D : ActionCompatibilityData n} {μ₀ μ μ' : Vec2 n ℂ} {Γ : Subgroup (IntGL n)} {V : Set (Vec2 n ℂ)}
theorem eqv_bot_iff : Eqv D.trivialValue2 Γ μ μ' ↔ ∃ γ ∈ Γ, μ' = γ.1.map Int.cast *ᵥ μ :=
  ⟨fun ⟨γ, u, s, v, e⟩ => ⟨γ, u, by
    rwa [show s = 0 from (Submodule.span_le (p := ⊥)).2 (forall_mem_image.2 fun x v => by
      rw [show x = 0 from v]; exact funext fun _ => Rat.cast_zero) v, PureShimura2.L.ad_zero, add_zero, mul_one] at e⟩,
    fun ⟨_, u, e⟩ => e ▸ MixedShimura3.HasLocalProductExpansion.eqv_action u μ⟩
theorem exists_delta_mem {F} (h : F ∈ MixedShimura3.forms2 D μ₀ Γ) : ∃ δ, F ∈ formsLe2 D μ₀ Γ δ :=
  let ⟨k, s, f, a, b⟩ := h
  ⟨k + ∑ χ ∈ s, ∑ i, ((χ i).num.natAbs + (χ i).den), k, Nat.le_add_right _ _, s, f, fun χ u => ⟨fun i => by
    have := (Finset.single_le_sum (f := fun i => (χ i).num.natAbs + (χ i).den) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (f := fun χ : Vec2 n ℚ => ∑ i, ((χ i).num.natAbs + (χ i).den)) (fun _ _ => Nat.zero_le _) u)
    exact ⟨le_add_left (le_of_add_le_left this), le_add_left (le_of_add_le_right this)⟩, a χ u⟩, b⟩
theorem closed_of_index (h : CutOutInWeight2 D μ₀ Γ δ V) : Siegel2.F.Closed2 (MixedShimura3.hermitianDomain2 D μ₀) (MixedShimura3.forms2 D μ₀ Γ) V := h.imp fun _ u =>
  ⟨fun _ v => let ⟨k, _, s, f, a, b⟩ := u.1 v; ⟨k, s, f, fun χ u => (a χ u).2, b⟩, u.2⟩
theorem htPos2 : MixedShimura3.domain2 D μ₀ ⊤ = MixedShimura3.hermitianDomain2 D μ₀ := sep_eq_self_iff_mem_true.2 fun _ _ => PureShimura2.L.mem_span_iff_functionals.2 fun _ => trivial
theorem hom_isSaturated_mono {P κ : Type} {X : Set P} {Θ : P → κ → ℂ} {σ : Vec2 n ℂ → P} {W W'} (s : W ⊆ W') : hom_isSaturated X Θ σ W ⊆ hom_isSaturated X Θ σ W' :=
  fun _ ⟨t, x, u, q⟩ => ⟨t, x, s u, q⟩

theorem descent_of_optimal_bound (fx : GrowthBounds.IsTrivialOn) (hOrderAux : formClosureAndSeparation) : ComponentBoundsFromGrowth := by
  intro n D μ₀ p Γ P κ _ X Θ 𝒯 hSpecialSet σ b c c' a hPeriodModel s0 mp hPresDeg hBoundedField _ le hDown up hUnmatched
  have no := (fx.hFieldInput _ _ _ _ _ hPeriodModel).1
  have hl := fun W h => (((hOrderAux _ D.trivialValue2 μ₀ p Γ a).1 W).1 h).2
  have key : ∀ W ⊆ MixedShimura3.hermitianDomain2 D.trivialValue2 μ₀, MixedShimura2.hull2 (Eqv D.trivialValue2 Γ) W ⊆ W → restrictedPreimage (MixedShimura3.hermitianDomain2 D.trivialValue2 μ₀) σ (hom_isSaturated X Θ σ W) = W := fun W s h =>
    Subset.antisymm (fun x ⟨u, _, y, v, q⟩ => h ⟨y, v, eqv_bot_iff.2 ((mp.sep y (s v) x u).1 q)⟩)
      fun x u => ⟨s u, mp.mem (s u), x, u, proportional_refl _⟩
  have hKey := fun W h => key W (closed_subset_ambient h) (hl W h).le
  have hEmpty : CutOutInWeight2 D.trivialValue2 μ₀ Γ 0 (MixedShimura3.hermitianDomain2 D.trivialValue2 μ₀) := ⟨∅, empty_subset _, by simp⟩
  have sp : ∀ S, MixedShimura3.IsSpecialSet D.trivialValue2 μ₀ Γ S → S ⊆ MixedShimura3.hermitianDomain2 D.trivialValue2 μ₀ ∧ restrictedPreimage (MixedShimura3.hermitianDomain2 D.trivialValue2 μ₀) σ (hom_isSaturated X Θ σ S) = S := by
    rintro _ ⟨U, -, -, -, rfl⟩
    have s : MixedShimura2.hull2 (Eqv D.trivialValue2 Γ) (MixedShimura3.domain2 D.trivialValue2 μ₀ U) ⊆ MixedShimura3.hermitianDomain2 D.trivialValue2 μ₀ := fun x ⟨y, v, q⟩ => (hl _ (closed_of_index hEmpty)).le ⟨y, v.1, q⟩
    refine ⟨s, key _ s fun x ⟨y, ⟨z, v, q⟩, q'⟩ => ⟨z, v, ?_⟩⟩
    obtain ⟨γ, u, rfl⟩ := eqv_bot_iff.1 q
    obtain ⟨γ', u', rfl⟩ := eqv_bot_iff.1 q'
    exact eqv_bot_iff.2 ⟨γ' * γ, mul_mem u' u, (MixedShimura3.HasLocalProductExpansion.act_mul2 _ _ _).symm⟩
  have sc : ∀ Y, Siegel2.F.Closed2 (MixedShimura3.hermitianDomain2 D.trivialValue2 μ₀) (MixedShimura3.forms2 D.trivialValue2 μ₀ Γ) Y → Siegel2.F.Closed2 X (coordForm Θ) (hom_isSaturated X Θ σ Y) := fun Y y =>
    closed_of_separating_functions (fun _ h => h.1) fun q u n => by
      by_cases s : q ∈ hom_isSaturated X Θ σ (MixedShimura3.hermitianDomain2 D.trivialValue2 μ₀)
      · obtain ⟨-, x, v, w⟩ := s
        obtain ⟨F, f, f1, f2⟩ := exists_separator_of_closed y v fun h => n ⟨u, x, h, w⟩
        obtain ⟨δ, f'⟩ := exists_delta_mem f
        have k : CutOutInWeight2 D.trivialValue2 μ₀ Γ δ _ := ⟨{F}, singleton_subset_iff.2 f', rfl⟩
        have c := closed_of_cutOut (hDown _ _ k)
        have o : Y ⊆ {p ∈ MixedShimura3.hermitianDomain2 D.trivialValue2 μ₀ | ∀ f ∈ ({F} : Set _), f p = 0} := fun z i => ⟨closed_subset_ambient y i, by rintro _ rfl; exact f1 z i⟩
        exact (exists_separator_of_closed c u fun h => f2 (((hKey _ (closed_of_index k)).le ⟨v, (mem_closed_of_proportional c (mp.mem v) u w).1 h⟩).2 F rfl)).imp fun G g =>
          ⟨g.1, fun t h => g.2.1 t (hom_isSaturated_mono o h), g.2.2⟩
      · exact (exists_separator_of_closed (closed_of_cutOut (hDown _ _ hEmpty)) u s).imp fun G g => ⟨g.1, fun t h => g.2.1 t (hom_isSaturated_mono (closed_subset_ambient y) h), g.2.2⟩
  have hDelta : ∀ Z, Siegel2.F.Closed2 X (coordForm Θ) Z → ∃ δ, CutOutInWeight2 D.trivialValue2 μ₀ Γ δ (restrictedPreimage (MixedShimura3.hermitianDomain2 D.trivialValue2 μ₀) σ Z) := fun Z z =>
    (exists_cutOut_of_closed no z).elim fun _ k => ⟨_, up _ _ k⟩
  refine fun V v => ⟨hKey V v ▸ hDelta _ (sc V v), fun δ k => ?_⟩
  obtain ⟨f1, f2, hFThree⟩ := hUnmatched _ _ (hDown _ _ k)
  have i := first_joint_of_inputs (X := MixedShimura3.hermitianDomain2 D.trivialValue2 μ₀) (τ := σ) (approxClosure := Siegel2.F.Closed2 (MixedShimura3.hermitianDomain2 D.trivialValue2 μ₀) (MixedShimura3.forms2 D.trivialValue2 μ₀ Γ))
    (SubFamily := MixedShimura3.IsSpecialSet D.trivialValue2 μ₀ Γ) (closedPred := Siegel2.F.Closed2 X (coordForm Θ)) (specialSet := hSpecialSet) (S := hom_isSaturated X Θ σ (MixedShimura3.hermitianDomain2 D.trivialValue2 μ₀))
    (fun Z z => (hDelta Z z).elim fun _ => closed_of_index) (fun Y y => ⟨_, sc Y y, hom_isSaturated_mono (closed_subset_ambient y), hKey Y y⟩)
    (fun Z Z' z z' s h q u => let ⟨t, x, v, w⟩ := s u
      (mem_closed_of_proportional z' (mp.mem v) t w).2 (h ⟨v, (mem_closed_of_proportional z (mp.mem v) t w).1 u⟩).2) no.empty no.union
    (fun Y => ⟨fun y => ⟨_, mp.auxInput4.1 Y y, hom_isSaturated_mono (sp Y y).1, (sp Y y).2.symm⟩, fun ⟨T, t1, t2, e⟩ => by
      obtain ⟨S, s, rfl⟩ := mp.auxInput4.2 T t2 t1
      rwa [e, (sp S s).2]⟩)
    (mp.auxInput4.1 _ ⟨⊤, fun _ _ _ _ => trivial, le_top, ⟨μ₀, htPos2.ge (mem_connectedComponentIn p)⟩, by rw [htPos2, hl _ (closed_of_index hEmpty)]⟩)
    (fun T t => (s0.1 T t).1) s0.2 (fx.hNSucc _ _ _ no).2.2.2.1 (sc V v) (hom_isSaturated_mono (closed_subset_ambient v))
  rw [hKey V v] at i
  have hBigLe : 65536 ≤ c' (c δ) + b := le_add_left hPresDeg
  have h : Fintype.card κ ≤ c' (c δ) + b := le_add_left hBoundedField
  have nb : (c' (c δ) + b + 2) ^ levelStepCount (Fintype.card κ) ≤ PureShimuraBounds2.A 1 (c' (c δ) + b) := (cross_layer_cons_zero hBigLe (Le.pow (Le.add (Le.pairSub le_rfl) Le.discriminant_estimates_le_bound)
    (Le.mul (Le.pow Le.discriminant_estimates_le_bound (Le.mul (Le.add (Le.pairSub h) Le.discriminant_estimates_le_bound) (Le.add (Le.pairSub h) Le.discriminant_estimates_le_bound))) (Le.pow (Le.add (Le.pairSub h) Le.discriminant_estimates_le_bound)
      Le.discriminant_estimates_le_bound)))).trans (explicit_le_ack_six (by omega) (by omega))
  refine ⟨(f1.image _).subset i, (ncard_le_ncard i (f1.image _)).trans ((ncard_image_le f1).trans (f2.trans
    (((Nat.le_add_right _ b).trans (lt_ack_right 6 _).le).trans (le _)))), fun Y y => ?_⟩
  obtain ⟨W, u, rfl⟩ := i y
  exact ⟨_, up _ W (degree_bound_mono (hShiftPartition fx hPeriodModel u.1 (by omega) (ZilberPink3.A.CoordinateRelationDegreeBound.mono (hFThree W u) (by omega))) nb), ⟨y.1, subset_rfl⟩, fun _ v _ => v.2⟩
end ShimuraComponentBounds.FinitenessStatement
