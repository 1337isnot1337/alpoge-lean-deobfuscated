/- Reading edition
Proves basic algebra of contracted weighted tensors, including weight shifts, translation
invariance of expectations, locality and reachability under contraction, reindexing,
rescaling, and a symmetry swapping rows and columns with negated scale.
-/

module

public import P.Auxiliary.M.MatrixBlockCopyIndexEmbeddingPart2

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation
variable {A B A' B' : Type} [Fintype A] [Fintype B] [Fintype A'] [Fintype B'] (F : Flat)

theorem WeightedTensor.upper_stack_up (a : WeightedTensor) (c : ℝ) (x) : (a.up c).UpperStack x = a.UpperStack x + c := by
  exact (add_assoc _ _ _).symm

theorem WeightedTensor.Reaches.up {a b : WeightedTensor} (h : a.Reaches b) (c : ℝ) : (a.up c).Reaches (b.up c) :=
  Relation.ReflTransGen.lift (fun a : WeightedTensor => a.up c)
    (fun _ _ ⟨S, hT, hw⟩ => ⟨S, hT, fun x x' h0 hz => by
      rw [WeightedTensor.upper_stack_up, WeightedTensor.upper_stack_up]; linarith [hw x x' h0 hz]⟩) _ _ h

theorem WeightedTensor.ex_eq_of_upper_stack_eq (G : ℝ) (a : WeightedTensor) (wt : ∀ v, a.X v → ℝ) (w0 : ℝ)
    (h : ∀ x, (a.withGeometry a.y wt w0).UpperStack x = a.UpperStack x) : (a.withGeometry a.y wt w0).ex F G = a.ex F G :=
  ex_eq_of_mutual_reachability F G
    (Reaches.of_local_factorization id (fun _ => rfl) (fun _ _ => 1) (fun _ x => x) (fun _ => by simp [withGeometry])
      fun x _ => (h x).le)
    (Reaches.of_local_factorization id (fun _ => rfl) (fun _ _ => 1) (fun _ x => x) (fun _ => by simp [withGeometry])
      fun x _ => (h x).ge)

theorem WeightedTensor.ex_shift (G : ℝ) (a : WeightedTensor) (c : EuclideanPlane) : (a.shift c).ex F G = a.ex F G := by
  show (if a.T = 0 then _ else _) = _; unfold ex; split_ifs with h; rfl; rw [value_shift F a h]

theorem WeightedTensor.ex_eq_reflected_ex {F F' : Flat} (h : IsVerticalReflection F F') (G : ℝ) (a : WeightedTensor) :
    a.ex F' G = a.reflect2.ex F G := by
  unfold ex; show _ = if a.T = 0 then _ else _; split_ifs; rfl; rw [value_reflected h a]

theorem WeightedTensor.ex_eq_zero_of_tensor_eq_zero (G : ℝ) {a : WeightedTensor} (h : a.T = 0) : a.ex F G = 0 :=
  ex_eq_zero_of_eq_zero F G h

def Compatibility.shift (e : Compatibility A) (p : EuclideanPlane) : Compatibility A := { e with d := fun l => e.d l + p }

omit [Fintype A] in
theorem Compatibility.Loc.shift {e e' : Compatibility A} (h : e.Loc e') (p : EuclideanPlane) : (e.shift p).Loc (e'.shift p) := by
  obtain ⟨K, hK, hT, hw⟩ := h
  exact ⟨K, local_kernel_pullback hK (· + p) id id (fun v _ _ h => h v rfl) (fun v _ _ h => h v rfl), hT, hw⟩

theorem kernel_pair_upper_stack (s : ℝ) (t : Compatibility B) (u : Compatibility A) (k : B → A → ℚ) (z) :
    (contract2 s t u k).UpperStack z = t.UpperStack (fun l => z (.inl l)) + u.UpperStack fun l => z (.inr l) :=
  Compatibility.upper_stack_mul t u z

private theorem kernel_pair_tensor_eq_contraction (s : ℝ) (t : Compatibility B) (u : Compatibility A) (k : B → A → ℚ) (z) :
    (contract2 s t u k).T z =
      (((t.shift !₂[0, s]).mul u).ratio_scalar_descends fun _ : Unit => Function.uncurry k).T () z := by
  simp only [contract2, Compatibility.ratio_scalar_descends, Compatibility.mul, Compatibility.shift, Fintype.sum_prod_type, Function.uncurry_apply_pair,
    mul_assoc]

theorem kernel_pair_forward_of_loc {s : ℝ} {t t' : Compatibility B} {u u' : Compatibility A} (h : t.Loc t') (h' : u.Loc u')
    (k : B → A → ℚ) : (contract2 s t u k).ForwardStep (contract2 s t' u' k) := by
  obtain ⟨K, hK, hT, hw⟩ := ((h.shift !₂[0, s]).mul h').ratio_scalar_descends fun _ : Unit => Function.uncurry k
  exact WeightedTensor.forward_step_of_local_kernel hK (fun x => by simp only [kernel_pair_tensor_eq_contraction]; exact hT () x)
    fun x x' h0 => hw () x x' (by simpa only [kernel_pair_tensor_eq_contraction] using h0)

theorem kernel_pair_mono {s : ℝ} {t t' : Compatibility B} {u u' : Compatibility A} (h : t.Reaches t') (h' : u.Reaches u')
    (k : B → A → ℚ) : (contract2 s t u k).Reaches (contract2 s t' u' k) :=
  (Relation.ReflTransGen.lift (contract2 s · u k)
    (fun _ _ hs => kernel_pair_forward_of_loc (Compatibility.forward_step_iff_directions_and_loc.1 hs).2 (.refl2 u) k) _ _ h).trans
  (Relation.ReflTransGen.lift (contract2 s t' · k)
    (fun _ _ hs => kernel_pair_forward_of_loc (.refl2 t') (Compatibility.forward_step_iff_directions_and_loc.1 hs).2 k) _ _ h')

theorem kernel_pair_comap (s : ℝ) (t : Compatibility B) (u : Compatibility A) (φ : B' → B) (ψ : A' → A)
    {k' : B' → A' → ℚ} {k : B → A → ℚ}
    (h : ∀ f : B → A → ℚ, ∑ β, ∑ α, k' β α * f (φ β) (ψ α) = ∑ β, ∑ α, k β α * f β α) :
    contract2 s (t.comap2 φ) (u.comap2 ψ) k' = contract2 s t u k := by
  show (contract2 s t u k).withTensor2 _ = (contract2 s t u k).withTensor2 (contract2 s t u k).T
  congr 1; funext z
  simpa only [contract2, Compatibility.comap2, mul_assoc] using
    h fun β α => t.T β (fun l => z (.inl l)) * u.T α fun l => z (.inr l)

theorem kernel_pair_eq_diagonal_contraction (s : ℝ) (t : Compatibility B) (u : Compatibility A) (k : B → A → ℚ) :
    contract2 s t u k = contract2 s t (u.ratio_scalar_descends k) fun β β' => ratIndicator (β = β') := by
  show (contract2 s t u k).withTensor2 (contract2 s t u k).T = (contract2 s t u k).withTensor2 _
  congr 1; funext z
  simp only [contract2, Compatibility.ratio_scalar_descends, mul_assoc, sum_indicator_eq_mul_rev]
  simp only [Finset.mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem kernel_pair_forward_of_contract_loc {s : ℝ} (t : Compatibility B) {u : Compatibility A} {u' : Compatibility A'} {k : B → A → ℚ}
    {k' : B → A' → ℚ} (h : (u.ratio_scalar_descends k).Loc (u'.ratio_scalar_descends k')) : (contract2 s t u k).ForwardStep (contract2 s t u' k') := by
  rw [kernel_pair_eq_diagonal_contraction s t u k, kernel_pair_eq_diagonal_contraction s t u' k']; exact kernel_pair_forward_of_loc (.refl2 t) h _

theorem kernel_pair_up (s : ℝ) (t : Compatibility B) (u : Compatibility A) (k : B → A → ℚ) (c c' : ℝ) :
    contract2 s (t.up c) (u.up c') k = (contract2 s t u k).up (c + c') := by
  simp only [contract2, Compatibility.up, WeightedTensor.up]; congr 1; ring

theorem kernel_pair_smul_reaches (s : ℝ) (t : Compatibility B) (u : Compatibility A) (c : ℚ) (k : B → A → ℚ) :
    (contract2 s t u fun β α => c * k β α).Reaches (contract2 s t u k) :=
  WeightedTensor.ForwardStep.commutant_bound_of_pow_sub <| kernel_pair_forward_of_contract_loc t <| Compatibility.Loc.of_weighted_pullback id (fun l _ _ hx => hx l rfl) (fun _ => c)
    (const_mem_local_kernel_monoid c) (fun _ _ => by simp only [Compatibility.ratio_scalar_descends, Finset.mul_sum, mul_assoc, id])
    fun _ _ _ => le_rfl

private theorem shifted_kernel_pair_reaches_swap (s : ℝ) (t : Compatibility B) (u : Compatibility A) (k : B → A → ℚ) (p q : EuclideanPlane)
    (h : !₂[0, s] + p = q) (h' : p = !₂[0, -s] + q) :
    ((contract2 s t u k).shift p).Reaches ((contract2 (-s) u t fun α β => k β α).shift q) := by
  refine WeightedTensor.Reaches.of_local_factorization Sum.swap (fun v => ?_) (fun _ _ => 1)
    (fun | .inl _, x => x | .inr _, x => x) (fun z => ?_) fun z _ => ?_
  · rcases v with l | l
    · simp [WeightedTensor.shift, WeightedTensor.withGeometry, contract2, h', add_assoc]
    · simp [WeightedTensor.shift, WeightedTensor.withGeometry, contract2, ← h, add_assoc]
  · rw [prod_const_one, one_mul]; dsimp only [WeightedTensor.shift, WeightedTensor.withGeometry, contract2, Sum.swap_inl, Sum.swap_inr]
    rw [Finset.sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  · refine le_of_eq (Eq.trans ?_ (kernel_pair_upper_stack (-s) u t (fun α β => k β α) _).symm)
    exact (kernel_pair_upper_stack s t u k z).trans (add_comm _ _)

theorem kernel_pair_ex_swap (G s : ℝ) (t : Compatibility B) (u : Compatibility A) (k : B → A → ℚ) :
    (contract2 s t u k).ex F G = (contract2 (-s) u t fun α β => k β α).ex F G := by
  have h₁ := shifted_kernel_pair_reaches_swap s t u k 0 !₂[0, s] (by simp) (by ext i; fin_cases i <;> simp)
  have h₂ := shifted_kernel_pair_reaches_swap (-s) u t (fun α β => k β α) !₂[0, s] 0
    (by ext i; fin_cases i <;> simp) (by simp)
  rw [neg_neg] at h₂
  rw [← WeightedTensor.ex_shift F G (contract2 s t u k) 0,
    ← WeightedTensor.ex_shift F G (contract2 (-s) u t fun α β => k β α) !₂[0, s]]
  exact WeightedTensor.ex_eq_of_mutual_reachability F G h₁ h₂

theorem reflect_kernel_pair (s : ℝ) (t : Compatibility B) (u : Compatibility A) (k : B → A → ℚ) :
    (contract2 s t u k).reflect2 = contract2 (-s) t.reflect2 u.reflect2 k := by
  simp only [WeightedTensor.reflect2, WeightedTensor.withGeometry, contract2, Compatibility.reflect2]; congr 1; funext v
  rcases v with l | l <;> simp [reflectY]
  ext i; fin_cases i <;> simp [add_comm]

end AuxiliaryTheory.PlanarValuation
