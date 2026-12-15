import RationalAbc.LocalEstimate.GenericValues

/-!
# Extending the shear action to rational matrices

A shear parameter is regular outside a finite set. A K(X)-linear operator
realizes a matrix if for almost every c it carries each vector with
value x to a vector with value ρ(k)x, where k is the specialization.
Multiplication preserves this property. Over an infinite field K,
testing on 1 ⊗ x determines the operator uniquely.

We treat only K(X) over infinite K for P.M28492 lines 129–147.
The archive uses P.M81099 for arbitrary field extensions.
For finite K the cofinite condition is vacuous and gives no uniqueness.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open Filter Matrix TensorProduct
noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.GapFrame

variable {K W : Type} [Field K] [AddCommGroup W] [Module K W] {n : ℕ}

/-- A single determinant-one matrix over the local ring induces both
the rational matrix g and its specialization k. -/
def MatrixSpecialization (c : K) (g : SpecialLinearGroup (Fin 2) (RatFunc K))
    (k : SpecialLinearGroup (Fin 2) K) : Prop :=
  ∃ u : SpecialLinearGroup (Fin 2) (localRingAt (c : OnePoint K)),
    SpecialLinearGroup.map (localRingAt (c : OnePoint K)).subtype u = g ∧
    SpecialLinearGroup.map (specializeAt c) u = k

theorem MatrixSpecialization.unique {c : K} {g : SpecialLinearGroup (Fin 2) (RatFunc K)}
    {k l : SpecialLinearGroup (Fin 2) K} (h : MatrixSpecialization c g k) (h' : MatrixSpecialization c g l) : k = l := by
  obtain ⟨u, rfl, rfl⟩ := h
  obtain ⟨v, eq, rfl⟩ := h'
  have : v = u := by
    ext i j
    exact congrArg (fun a : SpecialLinearGroup (Fin 2) (RatFunc K) => a i j) eq
  rw [this]

namespace ShearAction
variable (R : ShearAction K W n)

def Realizes (g : SpecialLinearGroup (Fin 2) (RatFunc K))
    (F : Module.End (RatFunc K) (RatFunc K ⊗[K] W)) : Prop :=
  ∀ᶠ c : K in cofinite, ∃ k, MatrixSpecialization c g k ∧
    ∀ w x, HasValue c w x → HasValue c (F w) ((R.ρ k).1 x)

variable {R} {g h : SpecialLinearGroup (Fin 2) (RatFunc K)}
  {F G : Module.End (RatFunc K) (RatFunc K ⊗[K] W)}

theorem Realizes.mul (a : R.Realizes g F) (b : R.Realizes h G) : R.Realizes (g * h) (F * G) := by
  filter_upwards [a, b] with c hf hg
  obtain ⟨k, ⟨u, rfl, rfl⟩, hk⟩ := hf
  obtain ⟨l, ⟨v, rfl, rfl⟩, hl⟩ := hg
  refine ⟨_, ⟨u * v, map_mul _ _ _, rfl⟩, fun w x hx => ?_⟩
  rw [map_mul, map_mul]
  exact hk _ _ (hl w x hx)

theorem Realizes.unique [Infinite K] (a : R.Realizes g F) (b : R.Realizes g G) : F = G := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro r x
  have eq : F (1 ⊗ₜ x) = G (1 ⊗ₜ x) := by
    apply eq_of_generic_values
    filter_upwards [a, b] with c hf hg
    obtain ⟨k, hk, val⟩ := hf
    obtain ⟨l, hl, val'⟩ := hg
    obtain rfl := hk.unique hl
    have hx : HasValue c ((1 : RatFunc K) ⊗ₜ[K] x) x := ⟨0, zero_mem _, by simp⟩
    exact ⟨_, val _ _ hx, val' _ _ hx⟩
  have scalar : r ⊗ₜ[K] x = r • ((1 : RatFunc K) ⊗ₜ[K] x) := by
    rw [smul_tmul', smul_eq_mul, mul_one]
  rw [scalar, map_smul, map_smul, eq]

variable (R)

theorem realizes_lower (r : RatFunc K) :
    R.Realizes (lower r) (∑ l ∈ Finset.range (2 * n + 1), r ^ l • (R.U l).baseChange (RatFunc K)) := by
  filter_upwards [eventually_regular r] with c hc
  let a : localRingAt (c : OnePoint K) := ⟨r, hc⟩
  refine ⟨lower (specializeAt c a), ⟨lower a, map_lower _ _, map_lower _ _⟩, ?_⟩
  intro w x hx
  rw [R.lower_sum]
  exact value_sum_action a _ _ hx

theorem realizes_upper (r : RatFunc K) :
    R.Realizes (upper r) (∑ l ∈ Finset.range (2 * n + 1), r ^ l • (R.V l).baseChange (RatFunc K)) := by
  filter_upwards [eventually_regular r] with c hc
  let a : localRingAt (c : OnePoint K) := ⟨r, hc⟩
  refine ⟨upper (specializeAt c a), ⟨upper a, map_upper _ _, map_upper _ _⟩, ?_⟩
  intro w x hx
  rw [R.upper_sum]
  exact value_sum_action a _ _ hx

theorem realizes_one : R.Realizes 1 1 := by
  refine Eventually.of_forall fun c => ⟨1, ⟨1, map_one _, map_one _⟩, ?_⟩
  intro w x hx
  rw [map_one]
  exact hx

theorem exists_action (g : SpecialLinearGroup (Fin 2) (RatFunc K)) :
    ∃ F, R.Realizes g F := by
  refine shear_induction (p := fun g => ∃ F, R.Realizes g F) (fun a => ⟨_, R.realizes_lower a⟩)
    (fun a => ⟨_, R.realizes_upper a⟩) ?_ g
  rintro _ _ ⟨F, hf⟩ ⟨G, hg⟩
  exact ⟨_, hf.mul hg⟩

variable [Infinite K]

/-- Choose any realizing operator. It is unique over an infinite field.
The unit and product laws identify its inverse at the inverse matrix. -/
def liftAction : SpecialLinearGroup (Fin 2) (RatFunc K) →*
    (Module.End (RatFunc K) (RatFunc K ⊗[K] W))ˣ :=
  MonoidHom.toHomUnits {
    toFun := fun g => (R.exists_action g).choose
    map_one' := (R.exists_action 1).choose_spec.unique R.realizes_one
    map_mul' := fun g h => (R.exists_action (g * h)).choose_spec.unique
      ((R.exists_action g).choose_spec.mul (R.exists_action h).choose_spec) }

theorem realizes_action (g : SpecialLinearGroup (Fin 2) (RatFunc K)) :
    R.Realizes g (R.liftAction g).1 := (R.exists_action g).choose_spec

end ShearAction
end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.GapFrame
