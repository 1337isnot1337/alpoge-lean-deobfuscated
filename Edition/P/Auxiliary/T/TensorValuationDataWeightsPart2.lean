/- Reading edition
Packages averaged tensor valuation data and defines exponential weights that are positive
and multiplicative under tensor products. Introduces a predicate for decompositions into
integral summands with bounded total weight, closed under sums, restrictions and
tensoring.
-/

module

public import P.Auxiliary.E.ExponentialValuationAveragingBounds
public import P.Auxiliary.F.FirstMomentValuationExtensionPart2

@[expose] public section

open Finset

namespace AuxiliaryTheory.ExtensionClass
open FirstMomentExtension

theorem sum_eq_subtype_of_support {ι M : Type} [Fintype ι] [AddCommMonoid M]
    (p : ι → Prop) [DecidablePred p] {f : ι → M}
    (h : ∀ j, f j ≠ 0 → p j) : ∑ j, f j = ∑ j : {j // p j}, f j :=
  (sum_filter_of_ne fun j _ => h j).symm.trans (sum_subtype _ (fun j => by simp) f)

structure ComparisonData (P Z Ω : Type) [Fintype Ω] where
  O : GrowthClass
  F : TensorValuation P
  w : Ω → ℝ
  σ : Ω → Z → P
  mod : F.AsympMonotone O
  nonneg : ∀ ω, 0 ≤ w ω
  total : ∑ ω, w ω = 1

namespace ComparisonData
variable {P Z Ω : Type} [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z] [Fintype Ω]
  (D : ComparisonData P Z Ω) {X X' : P → Type} {Y Y' Y'' : P ⊕ Z → Type} [∀ p, Fintype (X p)]
  [∀ p, Fintype (X' p)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Y' v)] [∀ v, Fintype (Y'' v)]

noncomputable def G : ℝ := D.F.g (id : P → P) + 1

noncomputable def φ (B : (∀ p, X p) → ℚ) : ℝ := Real.exp (D.F.val (mkLabeled B id) / D.G)

open Classical in
noncomputable def u (T : (∀ v, Y v) → ℚ) : ℝ := if T = 0 then 0 else
  Real.exp (mean2 D.F D.w D.σ (mkLabeled T id) / D.G)

omit [Fintype Z] [DecidableEq Z] in
theorem G_pos : 0 < D.G :=
  add_pos_of_nonneg_of_pos (D.F.g_nonneg2 _) one_pos

omit [Fintype Z] [DecidableEq Z] in
theorem phi_pos (B : (∀ p, X p) → ℚ) : 0 < D.φ B :=
  Real.exp_pos _

omit [Fintype Z] [DecidableEq Z] in
theorem phi_tensor {B : (∀ p, X p) → ℚ} {B' : (∀ p, X' p) → ℚ} (h : B ≠ 0) (h' : B' ≠ 0) :
    D.φ (tensor2 B B') = D.φ B * D.φ B' := by
  simp only [φ, D.F.mul _ _ _ h h', add_div, Real.exp_add]

theorem u_zero : D.u (0 : (∀ v, Y v) → ℚ) = 0 :=
  if_pos rfl

theorem u_of_ne_zero {T : (∀ v, Y v) → ℚ} (h : T ≠ 0) :
    D.u T = Real.exp (mean2 D.F D.w D.σ (mkLabeled T id) / D.G) :=
  if_neg h

theorem u_nonneg (T : (∀ v, Y v) → ℚ) : 0 ≤ D.u T := by
  unfold u; split_ifs <;> positivity

theorem u_mono_of_ratRestricts {S : (∀ v, Y v) → ℚ} {T : (∀ v, Y' v) → ℚ} (h : RatRestricts S T) : D.u S ≤ D.u T := by
  rcases eq_or_ne S 0 with rfl | hS
  · exact D.u_zero.trans_le (D.u_nonneg T)
  rw [D.u_of_ne_zero hS, D.u_of_ne_zero (h.ne_zero_of_ne_zero hS), Real.exp_le_exp, div_le_div_iff_of_pos_right D.G_pos]
  exact sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ((D.F.comap2 _).upper_companion h id) (D.nonneg ω)

theorem u_tensor (S : (∀ v, Y v) → ℚ) (T : (∀ v, Y' v) → ℚ) : D.u (tensor2 S T) = D.u S * D.u T := by
  rcases eq_or_ne S 0 with rfl | hS
  · simp [show tensor2 (0 : (∀ v, Y v) → ℚ) T = 0 from funext fun _ => zero_mul _, u_zero]
  rcases eq_or_ne T 0 with rfl | hT
  · simp [show tensor2 S (0 : (∀ v, Y' v) → ℚ) = 0 from funext fun _ => mul_zero _, u_zero]
  rw [D.u_of_ne_zero (tensor_ne_zero hS hT), D.u_of_ne_zero hS, D.u_of_ne_zero hT, firstMoment_tensor _ _ hS hT, add_div,
    Real.exp_add]

omit [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z] in
theorem firstMoment_inl_eq_val (x : LabeledTensor P) : mean2 D.F D.w D.σ (mkLabeled x.T (Sum.inl ∘ x.y)) = D.F.val x := by
  show ∑ ω, D.w ω * D.F.val x = _
  rw [← sum_mul, D.total, one_mul]

theorem u_push_inl_eq_phi {B : (∀ p, X p) → ℚ} (h : B ≠ 0) : D.u (push Sum.inl B) = D.φ B := by
  rw [D.u_of_ne_zero (push_ne_zero h _)]
  exact congrArg (fun a => Real.exp (a / D.G))
    ((firstMoment_push D.F D.σ (mkLabeled B Sum.inl)).trans (D.firstMoment_inl_eq_val (mkLabeled B id)))

def HasIntegralDecomposition (T : (∀ v, Y v) → ℚ) (r : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (S : ι → (∀ v, Y v) → ℚ), T = ∑ j, S j ∧
    (∀ j, Integral (S j)) ∧ ∑ j, D.u (S j) ≤ r

variable {D} {T T' : (∀ v, Y v) → ℚ} {W : (∀ v, Y' v) → ℚ} {r r' : ℝ}

theorem HasIntegralDecomposition.self (h : Integral T) : D.HasIntegralDecomposition T (D.u T) :=
  ⟨Unit, inferInstance, fun _ => T, by simp, fun _ => h, by simp⟩

theorem HasIntegralDecomposition.mono (h : D.HasIntegralDecomposition T r) (hr : r ≤ r') : D.HasIntegralDecomposition T r' := by
  obtain ⟨ι, _, S, e, hi, hs⟩ := h
  exact ⟨ι, _, S, e, hi, hs.trans hr⟩

theorem HasIntegralDecomposition.nonneg2 (h : D.HasIntegralDecomposition T r) : 0 ≤ r := by
  obtain ⟨_, _, _, -, -, hs⟩ := h
  exact (sum_nonneg fun _ _ => D.u_nonneg _).trans hs

theorem HasIntegralDecomposition.curve_coordinates_integral_over_x (h : D.HasIntegralDecomposition T r) : Integral T := by
  obtain ⟨ι, _, S, rfl, hi, -⟩ := h
  choose n hn using hi
  exact fun x => ⟨∑ j, n j x, by simp [hn]⟩

theorem HasIntegralDecomposition.add (h : D.HasIntegralDecomposition T r) (h' : D.HasIntegralDecomposition T' r') : D.HasIntegralDecomposition (T + T') (r + r') := by
  obtain ⟨ι, _, S, rfl, hi, hs⟩ := h
  obtain ⟨ι', _, S', rfl, hi', hs'⟩ := h'
  exact ⟨ι ⊕ ι', inferInstance, Sum.elim S S', by simp [Fintype.sum_sum_type], Sum.rec hi hi',
    by simpa [Fintype.sum_sum_type] using add_le_add hs hs'⟩

theorem HasIntegralDecomposition.of_intRestricts (h : D.HasIntegralDecomposition T r) (hW : IntRestricts W T) : D.HasIntegralDecomposition W r := by
  obtain ⟨ι, _, S, rfl, hi, hs⟩ := h
  obtain ⟨A, hA⟩ := hW
  refine ⟨ι, inferInstance, fun j => localApply (fun v a b => (A v a b : ℚ)) (S j), ?_,
    fun j => IntRestricts.curve_coordinates_integral_over_x ⟨A, fun _ => rfl⟩ (hi j),
    (sum_le_sum fun j _ => D.u_mono_of_ratRestricts ⟨_, fun _ => rfl⟩).trans hs⟩
  funext x
  rw [hA x, localApply_sum]

protected theorem HasIntegralDecomposition.tensor2 (h : D.HasIntegralDecomposition T r) (hW : Integral W) :
    D.HasIntegralDecomposition (tensor2 T W) (r * D.u W) := by
  obtain ⟨ι, _, S, rfl, hi, hs⟩ := h
  refine ⟨ι, inferInstance, fun j => tensor2 (S j) W, funext fun z => ?_, fun j => (hi j).tensor2 hW, ?_⟩
  · simp [tensor2, sum_mul]
  · simpa [u_tensor, ← sum_mul] using mul_le_mul_of_nonneg_right hs (D.u_nonneg W)

variable [Nonempty P]

theorem HasIntegralDecomposition.le {B : (∀ p, X p) → ℚ} (h : D.HasIntegralDecomposition T r) (hB : B ≠ 0)
    (hle : AsympRestricts D.O (push Sum.inl B) T) : D.φ B ≤ r := by
  classical
  obtain ⟨ι, _, S, rfl, hi, hs⟩ := h
  rw [sum_eq_subtype_of_support _ fun j (hj : S j ≠ 0) => hj] at hle
  rw [sum_eq_subtype_of_support (fun j => S j ≠ 0) (f := fun j => D.u (S j))
    fun j hj h0 => hj (h0 ▸ D.u_zero)] at hs
  refine (exp_val_le_sum_exp_weighted_val (σ := D.σ) D.mod D.nonneg D.total hB
    (fun j : {j // S j ≠ 0} => ⟨hi j, j.2⟩) hle
    (lt_add_one _).le D.G_pos).trans (Eq.trans_le ?_ hs)
  exact sum_congr rfl fun j _ => (D.u_of_ne_zero j.2).symm

theorem HasIntegralDecomposition.asymp_restricts_add {S S' : (∀ v, Y'' v) → ℚ} (h : D.HasIntegralDecomposition T r) (h' : D.HasIntegralDecomposition W r')
    (hT : T ≠ 0) (hW : W ≠ 0)
    (hS : AsympRestricts D.O S T) (hS' : AsympRestricts D.O S' W) :
    ∃ U : (∀ v, Σ _ : Bool, Y v × Y' v) → ℚ, AsympRestricts D.O (S + S') U ∧ D.HasIntegralDecomposition U (r + r') := by
  classical
  obtain ⟨t₀, -⟩ := Function.ne_iff.1 hT
  obtain ⟨w₀, -⟩ := Function.ne_iff.1 hW
  obtain ⟨T₁, hT₁, hTRatRestricts⟩ : ∃ T₁ : (∀ v, Y v × Y' v) → ℚ, IntRestricts T₁ T ∧ RatRestricts T T₁ :=
    ⟨_, IntRestricts.sub2 (fun v z => if z.2 = w₀ v then 1 else 0) (fun _ => Prod.fst) fun _ => rfl,
      (IntRestricts.sub' (fun v y => (y, w₀ v)) fun y => by simp).upper_companion⟩
  obtain ⟨W₁, hW₁, hWRatRestricts⟩ : ∃ W₁ : (∀ v, Y v × Y' v) → ℚ, IntRestricts W₁ W ∧ RatRestricts W W₁ :=
    ⟨_, IntRestricts.sub2 (fun v z => if z.1 = t₀ v then 1 else 0) (fun _ => Prod.snd) fun _ => rfl,
      (IntRestricts.sub' (fun v y => (t₀ v, y)) fun y => by simp).upper_companion⟩
  have hTIntegral := hT₁.curve_coordinates_integral_over_x h.curve_coordinates_integral_over_x
  have hWIntegral := hW₁.curve_coordinates_integral_over_x h'.curve_coordinates_integral_over_x
  obtain ⟨R, hR, hRSum⟩ := sigma_eq_sum fun b => cond b T₁ W₁
  refine ⟨sigmaTensor fun b => cond b T₁ W₁, ?_, ?_⟩
  · simpa using AsympRestricts.sum_le_sigma (S := fun b => cond b S S') (T := fun b => cond b T₁ W₁)
      (Bool.forall_bool.2 ⟨⟨hWIntegral, hWRatRestricts.ne_zero_of_ne_zero hW⟩, hTIntegral, hTRatRestricts.ne_zero_of_ne_zero hT⟩)
      (Bool.forall_bool.2 ⟨hS'.trans_ratRestricts hWIntegral hWRatRestricts, hS.trans_ratRestricts hTIntegral hTRatRestricts⟩)
  · rw [hR, Fintype.sum_bool]
    exact (h.of_intRestricts ((hRSum true).trans hT₁)).add (h'.of_intRestricts ((hRSum false).trans hW₁))

end ComparisonData

end AuxiliaryTheory.ExtensionClass
