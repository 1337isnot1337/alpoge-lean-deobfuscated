/- Reading edition
Defines kernels that factor into position-local pieces, proves closure under products,
composition and substitution of local maps, and shows applying a local kernel cannot
increase a flat valuation.
-/

module

public import P.Auxiliary.P.PolynomialDegenerationColorBounds

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.GradedValuationTheory
variable {P V V' V'' : Type} {X : V → Type} {X' : V' → Type} {X'' : V'' → Type}

def DependsOnlyOnLabel (y' : V' → P) (y : V → P) (p : P) (k : (∀ v, X' v) → (∀ v, X v) → ℚ) : Prop :=
  ∀ a a' b b', (∀ v, y' v = p → a v = a' v) → (∀ v, y v = p → b v = b' v) → k a b = k a' b'

def Loc (y' : V' → P) (y : V → P) (K : (∀ v, X' v) → (∀ v, X v) → ℚ) : Prop :=
  ∃ (s : Finset P) (k : P → (∀ v, X' v) → (∀ v, X v) → ℚ), (∀ p, DependsOnlyOnLabel y' y p (k p)) ∧
    ∀ a b, K a b = ∏ p ∈ s, k p a b

def applyKernel [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] (K : (∀ v, X' v) → (∀ v, X v) → ℚ)
    (T : (∀ v, X v) → ℚ) (a : ∀ v, X' v) : ℚ :=
  ∑ b, K a b * T b

section closure
variable {y' : V' → P} {y : V → P} {K K' : (∀ v, X' v) → (∀ v, X v) → ℚ}

theorem Loc.one2 : Loc y' y (fun (_ : ∀ v, X' v) (_ : ∀ v, X v) => (1 : ℚ)) :=
  ⟨∅, fun _ _ _ => 1, fun _ _ _ _ _ _ _ => rfl, fun _ _ => by simp⟩

theorem DependsOnlyOnLabel.compare_of_coordinate_dependence {p : P} (h : DependsOnlyOnLabel y' y p K) : Loc y' y K := by
  classical
  refine ⟨{p}, fun q => if q = p then K else fun _ _ => 1, fun q => ?_, fun a b => by simp⟩
  dsimp only
  split_ifs with hq
  · exact hq ▸ h
  · exact fun _ _ _ _ _ _ => rfl

theorem Loc.exists_extended_factorization (h : Loc y' y K) (t : Finset P) :
    ∃ (s : Finset P) (k : P → (∀ v, X' v) → (∀ v, X v) → ℚ), t ⊆ s ∧ (∀ p, DependsOnlyOnLabel y' y p (k p)) ∧
      ∀ u, s ⊆ u → ∀ a b, K a b = ∏ p ∈ u, k p a b := by
  classical
  obtain ⟨s, k, hk, hK⟩ := h
  refine ⟨t ∪ s, fun p a b => if p ∈ s then k p a b else 1, subset_union_left,
    fun p a a' b b' ha hb => by simp only [hk p a a' b b' ha hb], fun u hu a b => ?_⟩
  simp only [hK, prod_ite_mem, inter_eq_right.2 (union_subset_right hu)]

theorem Loc.mul (h : Loc y' y K) (h' : Loc y' y K') : Loc y' y fun a b => K a b * K' a b := by
  obtain ⟨s, k, -, hk, hK⟩ := h.exists_extended_factorization ∅
  obtain ⟨s', k', hs, hk', hK'⟩ := h'.exists_extended_factorization s
  refine ⟨s', fun p a b => k p a b * k' p a b, fun p a a' b b' ha hb => ?_, fun a b => ?_⟩
  · simp only [hk p a a' b b' ha hb, hk' p a a' b b' ha hb]
  · simp only [hK s' hs, hK' s' subset_rfl, ← prod_mul_distrib]

theorem Loc.abelianProd {ι : Type} (t : Finset ι) {L : ι → (∀ v, X' v) → (∀ v, X v) → ℚ}
    (h : ∀ i ∈ t, Loc y' y (L i)) :
    Loc y' y fun a b => ∏ i ∈ t, L i a b := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [prod_empty]
    exact Loc.one2
  | insert i t hi ih =>
    simp only [prod_insert hi]
    exact (h i (mem_insert_self i t)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Loc.congr (h : Loc y' y K) (e : ∀ a b, K' a b = K a b) : Loc y' y K' :=
  let ⟨s, k, hk, hK⟩ := h
  ⟨s, k, hk, fun a b => (e a b).trans (hK a b)⟩

theorem Loc.coordinate_product [Fintype V] {Y : V → Type} (y : V → P) (L : ∀ v, Y v → X v → ℚ) :
    Loc y y fun (a : ∀ v, Y v) (b : ∀ v, X v) => ∏ v, L v (a v) (b v) :=
  Loc.abelianProd univ fun v _ => DependsOnlyOnLabel.compare_of_coordinate_dependence (p := y v) fun a a' b b' ha hb => by
    simp only [ha v rfl, hb v rfl]

def IsLocalMap (y' : V' → P) (y : V → P) (g : (∀ v, X' v) → ∀ v, X v) : Prop :=
  ∀ v a a', (∀ u, y' u = y v → a u = a' u) → g a v = g a' v

open Classical in
theorem Loc.subst [Fintype V] {g : (∀ v, X' v) → ∀ v, X v} (hg : IsLocalMap y' y g) :
    Loc y' y fun a b => if b = g a then (1 : ℚ) else 0 := by
  refine (Loc.abelianProd univ fun v _ =>
    DependsOnlyOnLabel.compare_of_coordinate_dependence (p := y v) (K := fun a b => if b v = g a v then (1 : ℚ) else 0)
      fun a a' b b' ha hb => by simp only [hb v rfl, hg v a a' ha]).congr fun a b => ?_
  show (if b = g a then (1 : ℚ) else 0) = ∏ v, if b v = g a v then (1 : ℚ) else 0
  split_ifs with hb
  · simp [hb]
  · obtain ⟨v, hWitness⟩ := Function.ne_iff.1 hb
    exact (prod_eq_zero (mem_univ v) (if_neg hWitness)).symm

theorem IsLocalMap.of_coordinate_maps {h : V → V'} (hy : ∀ v, y' (h v) = y v) (r : ∀ v, X' (h v) → X v) :
    IsLocalMap y' y fun (a : ∀ v, X' v) v => r v (a (h v)) :=
  fun v a a' ha => congrArg (r v) (ha (h v) (hy v))

theorem Loc.pullback2 {U U' : Type} {Y : U → Type} {Y' : U' → Type} {w : U → P} {w' : U' → P}
    (h : Loc y' y K) {g : (∀ u, Y u) → ∀ v, X v} {g' : (∀ u, Y' u) → ∀ v, X' v}
    (hg : IsLocalMap w y g) (hg' : IsLocalMap w' y' g') :
    Loc w' w fun a b => K (g' a) (g b) :=
  let ⟨s, k, hk, hK⟩ := h
  ⟨s, fun p a b => k p (g' a) (g b), fun p a a' b b' ha hb =>
    hk p _ _ _ _ (fun v hWitness => hg' v a a' fun u hu => ha u (hu.trans hWitness))
      (fun v hWitness => hg v b b' fun u hu => hb u (hu.trans hWitness)), fun _ _ => hK _ _⟩

end closure

variable [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]

theorem applyKernel_add (K : (∀ v, X' v) → (∀ v, X v) → ℚ) (S T : (∀ v, X v) → ℚ) :
    applyKernel K (S + T) = applyKernel K S + applyKernel K T := by
  ext
  simp [applyKernel, mul_add, sum_add_distrib]

theorem applyKernel_zero (K : (∀ v, X' v) → (∀ v, X v) → ℚ) : applyKernel K (0 : (∀ v, X v) → ℚ) = 0 := by
  funext a
  simp [applyKernel]

open Classical in
theorem applyKernel_weighted_subst (c : (∀ v, X' v) → ℚ) (g : (∀ v, X' v) → ∀ v, X v) (T : (∀ v, X v) → ℚ)
    (a : ∀ v, X' v) :
    applyKernel (fun a b => c a * if b = g a then (1 : ℚ) else 0) T a = c a * T (g a) := by
  simp [applyKernel]

def patchState {ι : Type} [DecidableEq ι] (β : V → ι) (x₀ m : ∀ v, X v) (i : ι) (v : V) : X v :=
  if β v = i then m v else x₀ v

open Classical in
theorem sum_masked_assignments {ι : Type} [Fintype ι] [DecidableEq ι] (β : V → ι) (x₀ : ∀ v, X v)
    (H : (ι → ∀ v, X v) → ℚ) :
    ∑ μ : ι → ∀ v, X v, (∏ i, if ∀ v, β v ≠ i → μ i v = x₀ v then (1 : ℚ) else 0) * H μ =
      ∑ m, H (patchState β x₀ m) := by
  simp only [Fintype.prod_boole, boole_mul, ← sum_filter]
  refine (sum_nbij' (patchState β x₀) (fun μ v => μ (β v) v)
    (fun m _ => mem_filter.2 ⟨mem_univ _, fun i v hWitness => if_neg hWitness⟩) (fun _ _ => mem_univ _)
    (fun m _ => funext fun v => if_pos rfl) (fun μ h => funext fun i => funext fun v => ?_)
    fun _ _ => rfl).symm
  by_cases hWitness : β v = i
  · subst hWitness
    exact if_pos rfl
  · exact (if_neg hWitness).trans ((mem_filter.1 h).2 i v hWitness).symm

theorem Loc.comp {y'' : V'' → P} {y : V → P} {y' : V' → P} {K : (∀ v, X'' v) → (∀ v, X v) → ℚ}
    {K' : (∀ v, X v) → (∀ v, X' v) → ℚ} (h : Loc y'' y K) (h' : Loc y y' K') (x₀ : ∀ v, X v) :
    Loc y'' y' fun a c => ∑ b, K a b * K' b c := by
  classical
  obtain ⟨s, k, hs, hk, hK⟩ := h.exists_extended_factorization (univ.image y)
  obtain ⟨u, k', hu, hk', hK'⟩ := h'.exists_extended_factorization s
  let β : V → u := fun v => ⟨y v, hu (hs (by simp))⟩
  refine ⟨u, fun p a c =>
      ∑ m, (if ∀ v, y v ≠ p → m v = x₀ v then 1 else 0) * (k p a m * k' p m c),
    fun p a a' c c' ha hc => sum_congr rfl fun m _ => by
      simp only [hk p a a' m m ha fun _ _ => rfl, hk' p m m c c' (fun _ _ => rfl) hc],
    fun a c => (sum_congr rfl fun m _ => ?_).trans
      ((sum_masked_assignments β x₀ fun μ => ∏ i : u, k i a (μ i) * k' i (μ i) c).symm.trans ?_)⟩
  · rw [hK u hu, hK' u subset_rfl, ← prod_mul_distrib, ← prod_coe_sort (s := u)]
    exact prod_congr rfl fun i _ => congrArg₂ (· * ·)
      (hk i a a m _ (fun _ _ => rfl) fun v hWitness => (if_pos (Subtype.ext hWitness)).symm)
      (hk' i m _ c c (fun v hWitness => (if_pos (Subtype.ext hWitness)).symm) fun _ _ => rfl)
  · simp only [← prod_coe_sort (s := u), Fintype.prod_sum, ← prod_mul_distrib]
    exact sum_congr rfl fun μ _ => prod_congr rfl fun i _ => congrArg (· * _)
      (if_congr (forall_congr' fun v => imp_congr_left (not_congr Subtype.ext_iff)) rfl rfl)

theorem applyKernel_comp [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)]
    (K : (∀ v, X'' v) → (∀ v, X v) → ℚ) (K' : (∀ v, X v) → (∀ v, X' v) → ℚ)
    (T : (∀ v, X' v) → ℚ) :
    applyKernel K (applyKernel K' T) = applyKernel (fun a c => ∑ b, K a b * K' b c) T := by
  funext a
  simp only [applyKernel, mul_sum, sum_mul, mul_assoc]
  exact sum_comm

theorem Loc.exists_finite_label_factorization [Fintype V'] {y' : V' → P} {y : V → P}
    {K : (∀ v, X' v) → (∀ v, X v) → ℚ} (h : Loc y' y K) (x₀ : ∀ v, X v) :
    ∃ (s : Finset P) (α : V' → s) (β : V → s) (L : s → (∀ v, X' v) → (∀ v, X v) → ℚ),
      Subtype.val ∘ α = y' ∧ Subtype.val ∘ β = y ∧ open Classical in
      ∀ T x, push α (applyKernel K T) x =
        localApply (X := fun _ => ∀ v, X' v) (Y := fun _ => ∀ v, X v) L (push β T) x := by
  classical
  obtain ⟨s, k, hs, hk, hK⟩ := h.exists_extended_factorization (univ.image y ∪ univ.image y')
  let α : V' → s := fun v => ⟨y' v, hs (by simp)⟩
  let β : V → s := fun v => ⟨y v, hs (by simp)⟩
  refine ⟨s, α, β, fun i a m => (if ∀ v, β v ≠ i → m v = x₀ v then 1 else 0) * k i a m,
    rfl, rfl, fun T x => ?_⟩
  have e := sum_masked_assignments β x₀ fun μ => (∏ i : s, k i (x i) (μ i)) * push β T μ
  simp only [localApply, push, applyKernel, mul_assoc, prod_mul_distrib] at e ⊢
  refine (sum_congr rfl fun m _ => ?_).trans e.symm
  rw [hK s subset_rfl, ← prod_coe_sort (s := s)]
  exact congrArg₂ (· * ·) (prod_congr rfl fun i _ =>
    hk i _ _ _ _ (fun v hWitness => congrFun (congrArg x (Subtype.ext hWitness)) v)
      fun v hWitness => (if_pos (Subtype.ext hWitness)).symm)
    (congrArg T (funext fun v => (if_pos rfl).symm))

theorem val_applyKernel_le [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] (F : TensorValuation P)
    {y' : V' → P} {y : V → P} {K : (∀ v, X' v) → (∀ v, X v) → ℚ} (h : Loc y' y K)
    (T : (∀ v, X v) → ℚ) :
    F.val (mkLabeled (applyKernel K T) y') ≤ F.val (mkLabeled T y) := by
  classical
  by_cases hT : T = 0
  · rw [hT, applyKernel_zero, F.zero]
    exact F.nonneg2 _
  obtain ⟨x₀, -⟩ := Function.ne_iff.1 hT
  obtain ⟨s, α, β, L, hα, hβ, hL⟩ := h.exists_finite_label_factorization x₀
  rw [← hα, ← F.push' α, ← hβ, ← F.push' β]
  exact F.upper_companion ⟨L, hL T⟩ _

end AuxiliaryTheory.PlanarValuation.GradedValuationTheory
