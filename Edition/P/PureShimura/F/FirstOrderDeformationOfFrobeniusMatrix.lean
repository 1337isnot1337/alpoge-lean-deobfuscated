/- Reading edition
Builds the first-order jet ring hom into a trivial square-zero extension and an evaluation
map at square-zero parameters. Derives that a small coordinate change alters the Frobenius
matrix by a linear adjoint correction.
-/

import P.PureShimura.F.FunctorialityOfFrobeniusStructures

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.TriBits
open Matrix TrivSqZeroExt
open Transfer4 (WeightedLieData)
variable {n l p m : ℕ} {H : WeightedLieData n l} {μ : Fin l → ℤ} {Λ : FiniteGrowthAlgebra.AuxVar2 l} {A R : Type} [CommRing A] [CommRing R]
  {a : LocalAlgebraicChart n m R} {x x' : R →+* A} {G G' : SquareMatrix n A} {φ : A →+* A}

variable (m A) in
abbrev ReducedFourVertexData := TrivSqZeroExt A (Fin m → A)
variable (a x) in
def firstOrderJetHom : R →+* ReducedFourVertexData m A where
  toFun f := (x f, fun j => x (a.d j f))
  map_one' := TrivSqZeroExt.ext (map_one x) (funext fun j => (congrArg x (a.d j).map_one_eq_zero).trans (map_zero x))
  map_zero' := TrivSqZeroExt.ext (map_zero x) (funext fun j => (congrArg x (map_zero (a.d j))).trans (map_zero x))
  map_add' f g := TrivSqZeroExt.ext (map_add x f g) (funext fun j => (congrArg x (map_add (a.d j) f g)).trans (map_add x _ _))
  map_mul' f g := TrivSqZeroExt.ext (map_mul x f g) (funext fun j => show x (a.d j (f * g)) =
    x f * x (a.d j g) + x (a.d j f) * x g by simp [mul_comm])
def evalSquareZero (ε : Fin m → A) (s : ∀ v w, (ε ⬝ᵥ v) * (ε ⬝ᵥ w) = 0) : ReducedFourVertexData m A →+* A where
  toFun u := u.fst + ε ⬝ᵥ u.snd
  map_one' := by simp
  map_zero' := by simp
  map_add' u v := by simp only [fst_add, snd_add, dotProduct_add]; ring
  map_mul' u v := by
    rw [fst_mul, snd_mul, dotProduct_add, op_smul_eq_smul, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    linear_combination -s u.snd v.snd
theorem exists_derivation : ∃ d : right2 (ReducedFourVertexData m A), ∀ u, d u = inr u.snd :=
  ⟨Derivation.mk' (AddMonoidHom.toIntLinearMap (AddMonoidHom.mk' (fun u : ReducedFourVertexData m A => (inr u.snd : ReducedFourVertexData m A)) fun u v => inr_add _ _ _))
    fun u v => show (inr (u * v).snd : ReducedFourVertexData m A) = u * inr v.snd + v * inr u.snd from
      TrivSqZeroExt.ext (by simp) (by simp [snd_mul]), fun _ => rfl⟩
def baseProjection : ReducedFourVertexData m A →+* A := (fstHom A A (Fin m → A)).toRingHom
theorem sqZeroExt_padicRegularComplete (P : TorsionApproximation p A) : TorsionApproximation p (ReducedFourVertexData m A) := padicRegularComplete_of_addEquiv_pi (ι := Option (Fin m))
  { (Equiv.piOptionEquivProd (β := fun _ => A)).symm with map_add' := fun u v => funext fun i => by cases i <;> rfl } P
theorem lift_sqZeroExt_frobenius (L' : Lift p φ) : Lift p ((algebraMap A (ReducedFourVertexData m A)).comp (φ.comp baseProjection)) := fun u => by
  obtain ⟨c, h⟩ := Ideal.mem_span_singleton.1 (L' u.fst)
  refine Ideal.mem_span_singleton.2 ⟨inl c - inr (u.fst ^ p.pred • u.snd), TrivSqZeroExt.ext ?_ ?_⟩
  · rw [fst_sub, fst_pow, fst_mul, fst_natCast, fst_sub, fst_inl, fst_inr, sub_zero]; exact h
  · rw [snd_sub, snd_pow, ← nsmul_eq_mul, snd_smul, snd_sub, snd_inl, snd_inr, zero_sub, smul_neg]; exact zero_sub _
theorem frobeniusMatrix_first_order_change (fb : FrobeniusStructureUniqueAt p H μ Λ a) (P : TorsionApproximation p A) (L' : Lift p φ) {ε : Fin m → A} (s : ∀ v w, (ε ⬝ᵥ v) * (ε ⬝ᵥ w) = 0)
    (hComp25 : (evalSquareZero ε s).comp (firstOrderJetHom a x) = x') (t : ∀ j, x' (a.t j) - x (a.t j) = ε j) (z : ∀ i, φ (ε i) = 0) (b : IsLiftCompatible p H a φ x G)
    (b' : IsLiftCompatible p H a φ x' G') : G' = G - G * ad H.L A (∑ j, ε j • fun c => x (a.A j c)) := by
  obtain ⟨⟨M, c, -⟩, k⟩ := fb _ _ (firstOrderJetHom a x) (sqZeroExt_padicRegularComplete P) (lift_sqZeroExt_frobenius L')
  obtain ⟨d, hd⟩ := exists_derivation (m := m) (A := A)
  obtain rfl : M.map baseProjection = G := (fb A φ x P L').1.unique (map_of_comp_eq2 c baseProjection rfl) b
  obtain rfl : M.map (evalSquareZero ε s) = G' := (fb A φ x' P L').1.unique (hComp25 ▸ map_of_comp_eq2 c (evalSquareZero ε s) (RingHom.ext fun u =>
    show φ (u.fst + ε ⬝ᵥ u.snd) = φ u.fst + ε ⬝ᵥ 0 by simp [dotProduct, z])) b'
  have hDifferenceEq : ∀ u, evalSquareZero ε s (d u) = evalSquareZero ε s u - baseProjection u := fun u => (congrArg _ (hd u)).trans
    (show 0 + ε ⬝ᵥ u.snd = u.fst + ε ⬝ᵥ u.snd - u.fst by ring)
  have w : ∀ (j : Fin m) u, ε j * evalSquareZero ε s u = ε j * baseProjection u := fun j u => by
    have := s (Pi.single j 1) u.snd
    rw [dotProduct_single_one] at this
    exact (mul_add _ _ _).trans ((congrArg _ this).trans (add_zero _))
  have fl := ((k M c).2.1 d).trans ((congrArg (ad H.L _ · * M) (Finset.sum_eq_zero fun j _ =>
    (congrArg (· • _) ((hd _).trans (inr_zero _))).trans (zero_smul _ _))).trans (by rw [L.ad_zero, zero_mul]))
  replace t : ∀ j, evalSquareZero ε s (d (firstOrderJetHom a x (a.t j))) = ε j := fun j =>
    (hDifferenceEq _).trans ((congrArg (· - _) (DFunLike.congr_fun hComp25 _)).trans (t j))
  have hEvalEq : ∀ f, x f = baseProjection (firstOrderJetHom a x f) := fun _ => rfl
  clear k c b b' hComp25 hd fb
  ext i j
  have := congrArg (evalSquareZero ε s) (congrFun₂ fl i j)
  rw [Matrix.add_apply, map_add, map_apply, hDifferenceEq, L.ad_sum, Finset.mul_sum, Matrix.sum_apply, map_sum] at this
  rw [L.ad_sum, Finset.mul_sum, Matrix.sub_apply, Matrix.sum_apply, eq_sub_iff_add_eq, ← sub_eq_zero, add_sub_right_comm]
  refine Eq.trans (congrArg _ (Finset.sum_congr rfl fun q _ => ?_)) (this.trans (map_zero _))
  rw [L.ad_smul, L.ad_smul, mul_smul_comm, mul_smul_comm, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, t, w,
    show (fun c => x (a.A q c)) = baseProjection ∘ fun c => firstOrderJetHom a x (a.A q c) from rfl, ad_map_ringHom, ← Matrix.map_mul, map_apply]
theorem eq_sub_mul_ad_of_square_zero_difference (o : a.withinBounds p H μ Λ) (fb : FrobeniusStructureUniqueAt p H μ Λ a) (P : TorsionApproximation p A) (L' : Lift p φ)
    (sq : ∀ f g, (x' f - x f) * (x' g - x g) = 0) (z : ∀ i, φ (x' (a.t i) - x (a.t i)) = 0) (b : IsLiftCompatible p H a φ x G)
    (b' : IsLiftCompatible p H a φ x' G') : G' = G - G * ad H.L A (∑ j, (x' (a.t j) - x (a.t j)) • fun c => x (a.A j c)) := by
  have := P.2
  have ch := PureShimura2.IsPrimrecBoundedIndex.EtaleIdentityChart.chain_of_normal o.intervalProjection2 (Ideal.mem_span_singleton_self (p : A)) (x := x) (δ := x'.toAddMonoidHom - x.toAddMonoidHom)
    (fun f g => show x' (f * g) - x (f * g) = x f * (x' g - x g) + x g * (x' f - x f) by
      rw [map_mul, map_mul]; linear_combination sq f g) o.dt
  exact frobeniusMatrix_first_order_change fb P L' (fun v w => (Finset.sum_mul_sum _ _ _ _).trans (Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
    rw [mul_mul_mul_comm, sq, zero_mul])) (RingHom.ext fun f => (congrArg (x f + ·) (ch f).symm).trans (add_sub_cancel _ _))
    (fun _ => rfl) z b b'

end PureShimura2.LatticeModel.TriBits
