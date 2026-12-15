/- Reading edition
Assuming irreducibility, dimension and closure hypotheses, proves zero sets of bounded
polynomial families admit approximation by bounded degree data, with a computable bound in
the number of variables and degree.
-/

import P.AdditionalResults.D.DefinabilityOfLinearProjectionPredicates
import P.AdditionalResults.B.BasicClosurePropertiesOfDefinableFamilies
import P.AdditionalResults.U.UltrafilterSpecializationAndHeights

set_option autoImplicit false
noncomputable section
namespace HeightBounds15.CoordinateBoundAssembly
open MvPolynomial Filter Coordinates4 Bound2.A Complexes.FirstOrder3 Complexes.IndexedDefinability
open Diophantine3.SpecializationStatements (polynomialZeroLocus basicLocallyClosedSet Control)
open Complexes (IsBoundedZeroLocus BoundedPresentationIrreducible GenericSetEventuallyBounded)
section
variable {ι κ α : Type}
def SeparationDichotomy (n : ℕ) (T : Set (κ → ℂ)) (x : κ → ℂ) : Prop := (∃ A : Place2 κ, A.totalDegree ≤ n ∧ (∀ y ∈ T, eval y A = 0) ∧ eval x A ≠ 0) ∨ ∃ S, IsBoundedZeroLocus n T S ∧ (∃ y, y ∈ S) ∧ Complexes.IsBoundedIrreducible n (insert x S)

theorem snd (bounded_presentation_irreducible : BoundedPresentationIrreducible) [Fintype κ] {c : ℕ} {T : Set (κ → ℂ)} (h : ∀ x, ∃ n ≤ c, SeparationDichotomy n T x) : Control c T := by
  intro x hx P hP
  obtain ⟨n, l, ⟨A, a, b, d⟩ | ⟨S, ⟨B, -, e⟩, ⟨y, hy⟩, i⟩⟩ := h x
  · exact (d (hx A (a.trans l) b)).elim
  · by_contra o
    have s : S ⊆ T := fun z hz => (e.le hz).1
    have : y = x := funext fun k => by
      rcases (bounded_presentation_irreducible _ n _ i).2 P (X k - C (x k)) (by
        rintro z (rfl | hz)
        · simp
        · simp [hP z (s hz)]) with u | u
      · exact (o (u x (.inl rfl))).elim
      · simpa [sub_eq_zero] using u y (.inr hy)
    exact o (this ▸ hP y (s hy))

theorem exists_point_of_isPrime (P : Ideal (Place2 ι)) [P.IsPrime] : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra ℂ Ω) (y : ι → Ω), BoundContext.defectIdeal ℂ y = P := by
  let f : Place2 ι →ₐ[ℂ] FractionRing (Place2 ι ⧸ P) := (IsScalarTower.toAlgHom ℂ _ _).comp (Ideal.Quotient.mkₐ ℂ P)
  refine ⟨_, inferInstance, inferInstance, f ∘ X, Ideal.ext fun g => ?_⟩
  rw [BoundContext.defectIdeal, ← aeval_unique f, RingHom.mem_ker]
  exact (IsFractionRing.to_map_eq_zero_iff (R := Place2 ι ⧸ P) (x := Ideal.Quotient.mk P g)).trans Ideal.Quotient.eq_zero_iff_mem

def ConeAndEscapeRateProperties : Prop := ∀ (κ : Type) [Fintype κ] (U Z : Set (κ → ℂ)), Closed2 U Z → ∀ᶠ b in atTop, IsBoundedZeroLocus b U Z
theorem eventually_separationDichotomy (dom : GenericFilterMapOfRationalEvaluation) (genericSet_eventually_bounded : GenericSetEventuallyBounded) (cs : ConeAndEscapeRateProperties) [Fintype ι] [Fintype κ] (π : κ → ι) (q : α → Place2 ι) (w : Place2 ι) (x : κ → ℂ) : ∀ᶠ n in atTop, SeparationDichotomy n ((· ∘ π) '' basicLocallyClosedSet q w) x := by
  by_cases h : x ∈ polynomialZeroLocus ((· ∘ π) '' basicLocallyClosedSet q w)
  swap
  · simp only [polynomialZeroLocus, Set.mem_ofPred_eq, not_forall] at h
    obtain ⟨A, a, b⟩ := h
    exact (eventually_ge_atTop A.totalDegree).mono fun n l => .inl ⟨A, l, a, b⟩
  let M : Submonoid (Place2 ι) := ⟨⟨{F | ∃ f : Place2 κ, eval x f ≠ 0 ∧ ∀ y ∈ basicLocallyClosedSet q w, eval y F = 0 → eval (y ∘ π) f = 0}, fun ⟨f, a, b⟩ ⟨g, c, d⟩ =>
    ⟨f * g, by simp [a, c], fun y hy o => by
      rw [map_mul, mul_eq_zero] at o ⊢
      exact o.imp (b y hy) (d y hy)⟩⟩, 1, by simp, by simp⟩
  obtain ⟨P, hP, l, hDisjoint⟩ := Ideal.exists_le_prime_disjoint (vanishingIdeal ℂ (basicLocallyClosedSet q w)) M (Set.disjoint_left.2 fun F m ⟨f, a, b⟩ =>
    a (h f (by rintro _ ⟨y, hy, rfl⟩; exact b y hy (m y hy))))
  replace hDisjoint := Set.disjoint_left.1 hDisjoint
  obtain ⟨Ω, _, _, y, rfl⟩ := exists_point_of_isPrime P
  have d := dom ι κ Ω y (fun k => X (π k)) 1 (by simp)
  have e1 : (fun x : ι → ℂ => (eval x (1 : Place2 ι))⁻¹ • ev (fun k => X (π k)) x) = (· ∘ π) := by funext x k; simp [ev]
  have e2 : (fun k => aeval y (X (π k) : Place2 ι) / aeval y (1 : Place2 ι)) = y ∘ π := by funext k; simp
  rw [e1, e2] at d
  have pp : (BoundContext.defectIdeal ℂ (y ∘ π)).IsPrime := RingHom.ker_isPrime _
  have z : basicLocallyClosedSet q w ∈ gen (BoundContext.defectIdeal ℂ y) := mem_iInf_of_mem w (mem_iInf_of_mem (fun m => hDisjoint m ⟨1, by simp, fun u hu o => (hu.2 o).elim⟩) fun u hu =>
    ⟨fun a => hu.1 (l fun v hWitness => hWitness.1 a), hu.2⟩)
  have s : {u ∈ (· ∘ π) '' basicLocallyClosedSet q w | ∀ A ∈ (BoundContext.defectIdeal ℂ (y ∘ π) : Set (Place2 κ)), eval u A = 0} ∈ gen (BoundContext.defectIdeal ℂ (y ∘ π)) :=
    inter_mem (d.2 ▸ image_mem_map z) (mem_iInf_of_mem 1 (mem_iInf_of_mem ((Ideal.ne_top_iff_one _).1 pp.1) fun u hu A m => hu.1 m))
  have nb : (gen (BoundContext.defectIdeal ℂ (y ∘ π))).NeBot := d.2 ▸ d.1.map _
  refine ((cs κ _ _ ⟨_, rfl⟩).and (genericSet_eventually_bounded κ _ _ pp ?_ (mem_of_superset s (Set.subset_insert x _)))).mono fun n o => .inr ⟨_, o.1, nb.nonempty_of_mem s, o.2⟩
  rintro u (rfl | hu) f m
  · by_contra o
    refine hDisjoint (a := rename π f) ?_ ⟨f, o, fun v _ k => by rwa [eval_rename] at k⟩
    change aeval y (rename π f) = 0
    rw [aeval_rename]; exact m
  · exact hu.2 f m

theorem reduce2 {c : ℕ} {ι' κ' : Type} (f : ι ↪ ι') (s : κ → κ') (e : κ' → κ) (h : Function.LeftInverse e s) (π : κ → ι) (q : α → Place2 ι) (w : Place2 ι)
    (b : Control c ((· ∘ (f ∘ π ∘ e)) '' basicLocallyClosedSet (fun a => rename f (q a)) (rename f w))) : Control c ((· ∘ π) '' basicLocallyClosedSet q w) := by
  have m : ∀ z, z ∈ basicLocallyClosedSet (fun a => rename f (q a)) (rename f w) ↔ z ∘ f ∈ basicLocallyClosedSet q w := fun z => by simp only [basicLocallyClosedSet, Set.mem_ofPred_eq, eval_rename]
  have k : ∀ u : κ → ℂ, (u ∘ e) ∘ s = u := fun u => funext fun j => congrArg u (h j)
  intro x hx P hP
  have := b (x ∘ e) (fun A l o => by
    rw [← eval_rename]
    refine hx _ ((totalDegree_rename_le _ _).trans l) ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, rfl⟩ : ∃ z : ι' → ℂ, z ∘ f = y := ⟨_, Function.extend_comp f.injective y 0⟩
    rw [eval_rename]
    exact o _ ⟨z, (m z).2 hy, rfl⟩) (rename s P) (by
    rintro _ ⟨z, hz, rfl⟩
    rw [eval_rename]
    exact hP _ ⟨_, (m z).1 hz, (k _).symm⟩)
  rwa [eval_rename, k] at this
end

abbrev DynamicalFieldData (n : ℕ) := Fin n → Option (Fin n)
abbrev AssemblyIndex (n : ℕ) := DynamicalFieldData n × DynamicalFieldData n ⊕ DynamicalFieldData n ⊕ Fin n
def permutedZeroSet {n : ℕ} (v : AssemblyIndex n → ℂ) (π : Fin n → Fin n) : Set (Fin n → ℂ) := (· ∘ π) '' basicLocallyClosedSet (fun w => polyOfCoeffs9 fun w' => v (.inl (w, w'))) (polyOfCoeffs9 ((v ∘ .inr) ∘ .inl))
def LinearApproachCondition {n : ℕ} (b : ℕ) (v : AssemblyIndex n → ℂ) : Prop := ∀ π, SeparationDichotomy b (permutedZeroSet v π) ((v ∘ .inr) ∘ .inr)
section
variable (K : GaloisBasis) (E : Complexes.ClosureComparison.BoundedQuantifierDefinability) {Γ : EncodedContext} {N n : Γ.α → ℕ}
include K
theorem hasLocalProductExpansion_permutedZeroSet (hN : bigN Γ N) {v : ∀ a, AssemblyIndex (N a) → ℂ} (hWitness : Vec2 Γ v) {π : ∀ a, Fin (N a) → Fin (N a)} (hπ : Datum2 Γ π) : DefinableSetFamily Γ fun a => permutedZeroSet (v a) (π a) := by
  have t := sort_fin2 K hN
  have hBoundedLift : IsPrimrecBoundedIndex Γ fun a => DynamicalFieldData (N a) := ((K.sort_closure_properties Γ _ (fun _ => Unit) N).2.2.1 ((K.sort_closure_properties Γ _ (fun _ => Unit) N).2.2.1 t).1).2.1 hN
  have w := morphism_sigma_fst K Γ fun a => Fin (N a)
  have hEquivCard := index_projection_morphism K (Γ.flattenMatrix fun a => Fin (N a)) fun z => Fin (N z.1)
  have d := (K.sort_closure_properties ((Γ.flattenMatrix fun a => Fin (N a)).finiteIndex fun z => Fin (N z.1)) (fun z => Fin (N z.1.1)) (fun _ => Unit) fun z => N z.1.1).2.2.2.2.2.1 _ _ (hSizeBound17 K hEquivCard (hSizeBound17 K w hπ :) :)
    (isIndex_snd K (Γ.flattenMatrix fun a => Fin (N a)) fun z => Fin (N z.1))
  have φ : Vec2 (Γ.flattenMatrix fun a => Fin (N a)) fun z => z.2 ∘ π z.1 := (definable_comp_apply2 K hEquivCard (family_snd2 K Γ fun a => Fin (N a)) d :)
  have u := index_projection_morphism K Γ fun a => DynamicalFieldData (N a)
  have u1 := index_projection_morphism K (Γ.finiteIndex fun a => DynamicalFieldData (N a)) fun z => DynamicalFieldData (N z.1)
  have c : Vec2 (Γ.finiteIndex fun a => DynamicalFieldData (N a)) fun z w' => v z.1 (.inl (z.2, w')) :=
    (definable_comp_apply2 K u1 (isVector_pullback K u (Complexes.DefinablePolynomialMaps.evalCoeffs K hWitness :) :) (hCofWeight K (hSizeBound17 K u1 (isIndex_snd K Γ fun a => DynamicalFieldData (N a)) :) (isIndex_snd K (Γ.finiteIndex fun a => DynamicalFieldData (N a)) fun z => DynamicalFieldData (N z.1)) :) :)
  have q : Complexes.DefinablePolynomialMaps.IsAdmissibleMap Γ fun a w => polyOfCoeffs9 fun w' => v a (.inl (w, w')) := ((K.right_base_of_compatible_forms _ _ (hOrth3 K u t :)).1 _ (hSizeBound17 K u hN :)).2.1 _ c
  have r := ((K.right_base_of_compatible_forms _ _ t).1 _ hN).2.1 _ (Complexes.DefinablePolynomialMaps.evalCoeffs K (Complexes.DefinablePolynomialMaps.family_comp_inr K hWitness :) :)
  have s : DefinableSetFamily Γ fun a => basicLocallyClosedSet (fun w => polyOfCoeffs9 fun w' => v a (.inl (w, w'))) (polyOfCoeffs9 ((v a ∘ .inr) ∘ .inl)) :=
    (isFormula_and2 K (isFormula_forall_index3 K (hOrth3 K w hBoundedLift :) (eq K (Complexes.DefinablePolynomialMaps.family_ev_point K t q :) (definable_zero2 K _))) (isFormula_not2 K (eq K r.2 (definable_zero2 K _))) :)
  exact Complexes.FormulaClosureLemmas.constructible_image K t t (φ := fun a x => x ∘ π a) s φ
include E
theorem isFormula_separationDichotomy {κ : Γ.α → Type} [∀ a, NatCoded (κ a)] [∀ a, Fintype (κ a)] (t : IsPrimrecBoundedIndex Γ κ) (hn : bigN Γ n) {T : ∀ a, Set (κ a → ℂ)} (hT : DefinableSetFamily Γ T) {x : ∀ a, κ a → ℂ} (hx : Vec2 Γ x) :
    IsFormula Γ fun a => SeparationDichotomy (n a) (T a) (x a) := by
  refine isFormula_or2 K (Complexes.DefinablePolynomialMaps.isFormula_exists_bounded_poly2 K t E hn (fun a A => (∀ y ∈ T a, eval y A = 0) ∧ eval (x a) A ≠ 0) fun Δ σ m A hA => ?_)
    ((E K Γ κ t n hn).2.2 T (fun a S => (∃ y, y ∈ S) ∧ Complexes.IsBoundedIrreducible (n a) (insert (x a) S)) hT fun Δ σ m S hS => ?_)
  · have t' := hOrth3 K m t
    exact (isFormula_and2 K (isFormula_forall_vector2 K t' (isFormula_imp K (pS K m hT :) (eq K hA.2 (definable_zero2 K _)))) (isFormula_not2 K (eq K (definable_eval K t' hA (isVector_pullback K m hx :) :) (definable_zero2 K _))) :)
  · have t' := hOrth3 K m t
    have w := morphism_sigma_fst K Δ fun b => κ (σ b)
    have s : DefinableSetFamily Δ fun b => insert (x (σ b)) (S b) := (isFormula_or2 K (isFormula_family_eq K (hOrth3 K w t' :) (family_snd2 K Δ fun b => κ (σ b)) (isVector_pullback K w (isVector_pullback K m hx :) :) :) hS :)
    exact (isFormula_and2 K (isFormula_exists_point K t' hS) (Complexes.DefinablePolynomialMaps.isFormula_isBoundedIrreducible K t' E (hSizeBound17 K m hn :) s) :)
theorem hDetermined3 (hN : bigN Γ N) (hn : bigN Γ n) {v : ∀ a, AssemblyIndex (N a) → ℂ} (hWitness : Vec2 Γ v) : IsFormula Γ fun a => LinearApproachCondition (n a) (v a) := by
  have t := sort_fin2 K hN
  have u := index_projection_morphism K Γ fun a => Fin (N a) → Fin (N a)
  have v' := isVector_pullback K u hWitness
  exact (isFormula_forall_index3 K (((K.sort_closure_properties Γ _ (fun _ => Unit) N).2.2.1 t).2.1 hN) (isFormula_separationDichotomy K E (hOrth3 K u t :) (hSizeBound17 K u hn :) (hasLocalProductExpansion_permutedZeroSet K (hSizeBound17 K u hN :) v' (isIndex_snd K Γ fun a => Fin (N a) → Fin (N a)) :)
    (Complexes.DefinablePolynomialMaps.family_comp_inr K (Complexes.DefinablePolynomialMaps.family_comp_inr K v' :) :) :) :)

theorem exists_computable_approach_bound (L : DefinabilityLogic) (dom : GenericFilterMapOfRationalEvaluation) (bounded_presentation_irreducible : BoundedPresentationIrreducible) (genericSet_eventually_bounded : GenericSetEventuallyBounded) (cs : ConeAndEscapeRateProperties) : ∃ g : ℕ → ℕ, Computable g ∧ ∀ n c, g n ≤ c → ∀ (α : Type) (π : Fin n → Fin n) (q : α → Place2 (Fin n)) w,
    (∀ a, (q a).totalDegree ≤ n) → w.totalDegree ≤ n → Control c ((· ∘ π) '' basicLocallyClosedSet q w) := by
  have hN : bigN (top L) fun a => a.1 := K.num.2.2.2.1 (top L)
  have hWitness : Vec2 (top L) fun a (i : AssemblyIndex a.1) => a.2 (NatCoded.cd i) := K.termClosure_of_core.2.2.1 ((top L).finiteIndex fun a => AssemblyIndex a.1) (fun z => NatCoded.cd z.2) (isIndex_snd K (top L) fun a => AssemblyIndex a.1)
  have u := index_projection_morphism K (top L) fun _ => ℕ
  have f : IsFormula ((top L).finiteIndex fun _ => ℕ) fun z => LinearApproachCondition z.2 (z.1.2 ∘ (NatCoded.cd : AssemblyIndex z.1.1 → ℕ)) := (hDetermined3 K E (hSizeBound17 K u hN :) (isIndex_snd K (top L) fun _ => ℕ) (isVector_pullback K u hWitness :) :)
  obtain ⟨P, hP, e⟩ := f
  replace e : ∀ (k : ℕ) (t : ℕ → ℂ) (b : ℕ), LinearApproachCondition b (t ∘ (NatCoded.cd : AssemblyIndex k → ℕ)) ↔ P (k.pair b) t := fun k t b => e ⟨(k, t), b⟩
  have hExistsGood : ∀ (k : ℕ) (v : AssemblyIndex k → ℂ), ∃ b, LinearApproachCondition b v := fun k v => (eventually_all.2 fun π : Fin k → Fin k =>
    (eventually_separationDichotomy dom genericSet_eventually_bounded cs π _ _ _ : ∀ᶠ b in atTop, SeparationDichotomy b (permutedZeroSet v π) ((v ∘ .inr) ∘ .inr))).exists
  obtain ⟨g, hg, h⟩ := L.search P hP fun k t => (hExistsGood k _).imp fun b => (e k t b).1
  refine ⟨g, hg, fun n c l α π q w hq hw => snd bounded_presentation_irreducible fun x => ?_⟩
  have p := (K.right_base_of_compatible_forms (top L) (fun a => Fin a.1) (sort_fin2 K hN)).1 _ hN
  obtain ⟨c', rfl⟩ : ∃ c' : DynamicalFieldData n → ℂ, w = polyOfCoeffs9 c' := (p.1 (n, 0) w).1 hw
  obtain ⟨d, hd⟩ : ∃ d : DynamicalFieldData n × DynamicalFieldData n → ℂ, ∀ y, (∀ A ∈ Set.range q, eval y A = 0) ↔ ∀ w, eval y (polyOfCoeffs9 fun w' => d (w, w')) = 0 := p.2.2 (n, 0) (Set.range q) (Set.forall_mem_range.2 hq)
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℂ, t ∘ (NatCoded.cd : AssemblyIndex n → ℕ) = Sum.elim d (Sum.elim c' x) := ⟨_, Function.extend_comp NatCoded.inj _ 0⟩
  obtain ⟨b, l', o⟩ := h n t
  have o' := (e n t b).2 o π
  rw [ht] at o'
  have z : basicLocallyClosedSet q (polyOfCoeffs9 c') = basicLocallyClosedSet (fun w => polyOfCoeffs9 fun w' => d (w, w')) (polyOfCoeffs9 c') := Set.ext fun y => and_congr_left fun _ =>
    (Set.forall_mem_range (p := fun A => eval y A = 0)).symm.trans (hd y)
  rw [z]
  exact ⟨b, l'.trans l, o'⟩

theorem all (L : DefinabilityLogic) (dom : GenericFilterMapOfRationalEvaluation) (bounded_presentation_irreducible : BoundedPresentationIrreducible) (genericSet_eventually_bounded : GenericSetEventuallyBounded) (cs : ConeAndEscapeRateProperties) : ∃ g : ℕ → ℕ, Computable g ∧ ∀ (ι κ : Type) [Fintype ι] [Fintype κ] D c, g (Fintype.card ι + Fintype.card κ + D) ≤ c →
    ∀ (α : Type) (π : κ → ι) (q : α → Place2 ι) w, (∀ a, (q a).totalDegree ≤ D) → w.totalDegree ≤ D → Control c ((· ∘ π) '' basicLocallyClosedSet q w) := by
  refine (exists_computable_approach_bound K E L dom bounded_presentation_irreducible genericSet_eventually_bounded cs).imp fun g h => ⟨h.1, fun ι κ _ _ D c l α π q w hq hw => ?_⟩
  cases isEmpty_or_nonempty κ
  · exact fun x hx P hP => hx P (by rw [eq_C_of_isEmpty P, totalDegree_C]; exact c.zero_le) hP
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := ι) (β := Fin (Fintype.card ι + Fintype.card κ + D)) (by rw [Fintype.card_fin]; omega)
  obtain ⟨s⟩ := Function.Embedding.nonempty_of_card_le (α := κ) (β := Fin (Fintype.card ι + Fintype.card κ + D)) (by rw [Fintype.card_fin]; omega)
  exact reduce2 f s _ (Function.leftInverse_invFun s.injective) π q w (h.2 _ c l α _ _ _ (fun a => (totalDegree_rename_le _ _).trans ((hq a).trans le_add_self))
    ((totalDegree_rename_le _ _).trans (hw.trans le_add_self)))
end
end HeightBounds15.CoordinateBoundAssembly
