import RationalAbc.LocalEstimate.GenericAction

/-!
# Formulas for the rational action

Outside a finite set, a nonzero rational function and its inverse
are regular. For each weight i in [−n,n) the exponent −2i−1 can
therefore be used even when negative. Uniqueness over an infinite
field K gives the diagonal formula on K(X).

Reading edition of Alpöge–Anonymous–Claude, project 11. This gives
the K(X) case of P.M28492 lines 129–147 for infinite K.
-/

open Filter Matrix TensorProduct
noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.GapFrame

private theorem map_torus {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (a : Aˣ) :
    SpecialLinearGroup.map φ (torus a) = torus (Units.map φ.toMonoidHom a) := by
  ext i j
  change φ ((torus a).1 i j) = (torus (Units.map φ.toMonoidHom a)).1 i j
  fin_cases i <;> fin_cases j <;> simp [torus]

private theorem map_unit_power {A B : Type} [CommRing A] [Field B] (φ : A →+* B) (a : Aˣ) (m : ℤ) :
    φ ((a ^ m : Aˣ) : A) = (Units.map φ.toMonoidHom a : Bˣ).val ^ m := by
  rw [← Units.val_zpow_eq_zpow_val, ← map_zpow]
  rfl

namespace ShearAction
variable {K W : Type} [Field K] [AddCommGroup W] [Module K W] {n : ℕ}
  (R : ShearAction K W n)

theorem realizes_constant (g : SpecialLinearGroup (Fin 2) K) :
    R.Realizes (extendMatrix g) ((R.ρ g).1.baseChange (RatFunc K)) := by
  refine Eventually.of_forall fun c => ⟨g, ?_, fun _ _ h => value_baseChange _ h⟩
  have reg : regularMatrix (c : OnePoint K) (extendMatrix g) :=
    fun i j => regularAt_const _ (g i j)
  obtain ⟨u, eq⟩ := lift_regular _ reg
  refine ⟨u, eq, ?_⟩
  ext i j
  change RatFunc.eval (RingHom.id K) c ((u i j).1) = g i j
  have h : (u i j).1 = RatFunc.C (g i j) :=
    congrArg (fun a : SpecialLinearGroup (Fin 2) (RatFunc K) => a i j) eq
  rw [h, RatFunc.eval_C, RingHom.id_apply]

theorem realizes_torus (t : (RatFunc K)ˣ) :
    R.Realizes (torus t) (∑ i ∈ Finset.Ico (-(n : ℤ)) n,
      (t : RatFunc K) ^ (-2 * i - 1) • (R.π i).baseChange (RatFunc K)) := by
  filter_upwards [eventually_regular (t : RatFunc K),
    eventually_regular ((t⁻¹ : (RatFunc K)ˣ) : RatFunc K)] with c ht hi
  let A := localRingAt (c : OnePoint K)
  let u : Aˣ := ⟨⟨t, ht⟩, ⟨(t⁻¹ : (RatFunc K)ˣ).1, hi⟩, Subtype.ext t.val_inv, Subtype.ext t.inv_val⟩
  let t₀ := Units.map (specializeAt c).toMonoidHom u
  have eq : Units.map A.subtype.toMonoidHom u = t := Units.ext rfl
  refine ⟨torus t₀, ⟨torus u, ?_, map_torus _ _⟩, ?_⟩
  · rw [map_torus, eq]
  intro w x hx
  rw [R.torus_sum, LinearMap.sum_apply, LinearMap.sum_apply]
  refine value_sum _ fun i _ => ?_
  let m := -2 * i - 1
  have val := value_action ((u ^ m : Aˣ) : A) (R.π i) hx
  have rat : (((u ^ m : Aˣ) : A) : RatFunc K) = (t : RatFunc K) ^ m := by
    exact (map_unit_power A.subtype u m).trans (by rw [eq])
  rw [rat, map_unit_power] at val
  exact val

variable [Infinite K]

theorem lift_constant (g : SpecialLinearGroup (Fin 2) K) :
    (R.liftAction (extendMatrix g)).1 = (R.ρ g).1.baseChange (RatFunc K) :=
  (R.realizes_action _).unique (R.realizes_constant g)

theorem lift_lower (a : RatFunc K) :
    (R.liftAction (lower a)).1 = ∑ l ∈ Finset.range (2 * n + 1),
      a ^ l • (R.U l).baseChange (RatFunc K) :=
  (R.realizes_action _).unique (R.realizes_lower a)

theorem lift_upper (a : RatFunc K) :
    (R.liftAction (upper a)).1 = ∑ l ∈ Finset.range (2 * n + 1),
      a ^ l • (R.V l).baseChange (RatFunc K) :=
  (R.realizes_action _).unique (R.realizes_upper a)

theorem lift_torus (t : (RatFunc K)ˣ) :
    (R.liftAction (torus t)).1 = ∑ i ∈ Finset.Ico (-(n : ℤ)) n,
      (t : RatFunc K) ^ (-2 * i - 1) • (R.π i).baseChange (RatFunc K) :=
  (R.realizes_action _).unique (R.realizes_torus t)

end ShearAction
end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.GapFrame
