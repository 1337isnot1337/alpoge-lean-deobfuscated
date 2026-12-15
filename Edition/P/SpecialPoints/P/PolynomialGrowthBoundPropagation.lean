/- Reading edition
Defines eventual and polynomial growth size predicates and shows they propagate through
sums, products, powers, negation, subtraction, constants and polynomial evaluation, then
proves closure properties of polynomially bounded functions.
-/

import P.SpecialPoints.I.IteratedGrowthBoundTracking

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace PureShimuraBounds2.WeightedTensor
open Filter
def eventuallyBlock (P : ℕ → Prop) : KernelTestBounds := ⟨fun R => ∀ c ≥ R, P c, fun h l c m => h c (l.trans m)⟩
def Poly2 {α : Type} (b f : α → ℝ) : KernelTestBounds := ⟨fun R => ∀ x, 2 ≤ b x → |f x| ≤ b x ^ R, fun h l x m =>
  (h x m).trans (pow_le_pow_right₀ (one_le_two.trans m) l)⟩
def shiftedSize (X : ℕ) : ℝ := X + 2
def EndomorphismLevelData {α : Type} (b : α → ℝ) (f : α → ℕ) : KernelTestBounds := Poly2 b fun x => f x
variable [Sc] {S : KernelTestBounds} {i j n : ℕ} {P Q : ℕ → Prop} {α : Type} {b f g : α → ℝ} {u v : α → ℕ}
theorem of_eventually (h : ∀ᶠ c in atTop, P c) : ExponentVector (eventuallyBlock P) 0 Condition P := .of_dist_le2 h.exists fun R s => ⟨R, le_refl R, s R le_rfl⟩
theorem exists_eventual_threshold (h : ∀ᶠ c in atTop, P c) : ExponentVector (eventuallyBlock P) 0 Condition fun a => ∀ c ≥ a, P c := .of_dist_le2 (eventually_atTop.1 h) fun R s => ⟨R, le_refl R, s⟩
theorem exists_uniform_threshold_of_finite {P : ℕ → ℕ → Prop} (h : ∀ e, ∀ᶠ c in atTop, P e c) (n : ℕ) : ExponentVector (eventuallyBlock fun c => ∀ e ≤ n, P e c) 0 Condition fun c => ∀ e ≤ n, P e c :=
  of_eventually ((eventually_all_finite (Set.finite_le_nat n)).2 fun e _ => h e)
theorem of_exists (h : ∃ c, P c) : ExponentVector (eventuallyBlock P) 0 Condition P := .of_dist_le2 h fun R s => ⟨R, le_refl R, s R le_rfl⟩
namespace Control
instance eventuallyAnd [Control S (eventuallyBlock P) i] [Control S (eventuallyBlock Q) j] : Control S (eventuallyBlock fun c => P c ∧ Q c) (Nat.add i j) :=
  mono12 (T := (eventuallyBlock P).conj2 (eventuallyBlock Q)) fun _ h c m => ⟨h.1 c m, h.2 c m⟩
instance eventuallyGe [Control S (Condition n) i] : Control S (eventuallyBlock fun c => n ≤ c) i := mono12 (T := Condition n) fun _ h _ m => le_trans h m
instance eventuallyGt [Control S (Condition n.succ) i] : Control S (eventuallyBlock fun c => n < c) i := eventuallyGe
instance eventuallyForallLe {P : ℕ → ℕ → Prop} [x : Control S (Condition n) i] [y : ∀ e, Control (S.conj2 (Condition e)) (eventuallyBlock (P e)) j] :
    Control S (eventuallyBlock fun c => ∀ e ≤ n, P e c) (Nat.add j i) := ⟨fun R h c m e l =>
  (y e).le _ ⟨S.mono h (le_ack_iterate2 i R), le_trans l (x.le R h)⟩ c ((iterate_add_apply2 j i R).ge.trans m)⟩
instance polyGrowthReal {f : ℝ → ℝ} [Control S (Poly2 (· + 2) f) i] : Control S (eventuallyBlock fun c => ∀ x ≥ 0, |f x| ≤ (x + 2) ^ c) i :=
  mono12 (T := Poly2 (· + 2) f) fun _ h _ m x l => (Poly2 (· + 2) f).mono h m x (le_add_of_nonneg_left l)
instance polyGrowthNat {u : ℕ → ℕ} [Control S (EndomorphismLevelData (↑) u) i] : Control S (eventuallyBlock fun c => ∀ X, 2 ≤ X → u X ≤ X ^ c) i :=
  mono12 (T := EndomorphismLevelData (↑) u) fun _ h _ m X l => by
    exact_mod_cast (le_abs_self (u X : ℝ)).trans ((EndomorphismLevelData (↑) u).mono h m X (by exact_mod_cast l))
instance polyGrowthShifted {u : ℕ → ℕ} [Control S (EndomorphismLevelData shiftedSize u) i] : Control S (eventuallyBlock fun c => ∀ X, u X ≤ (X + 2) ^ c) i :=
  mono12 (T := EndomorphismLevelData shiftedSize u) fun _ h _ m X => by
    have := (le_abs_self (u X : ℝ)).trans ((EndomorphismLevelData shiftedSize u).mono h m X (le_add_of_nonneg_left X.cast_nonneg))
    rw [shiftedSize] at this; exact_mod_cast this
theorem poly_of_abs_le_base (h : ∀ x, 2 ≤ b x → |f x| ≤ b x) : Control S (Poly2 b f) 2 :=
  mono12 (T := Condition (1 : ℕ)) fun _ l => (Poly2 b f).mono (R := 1) (fun x m => (h x m).trans (pow_one _).ge) l
instance polyAdd [Control S (Poly2 b f) i] [Control S (Poly2 b g) j] : Control S (Poly2 b fun x => f x + g x) (Nat.add 1 (Nat.add i j)) :=
  combine_pow (T := Poly2 b f) (U := Poly2 b g) fun R h h' => (Poly2 b _).mono (fun x m => (abs_add_le _ _).trans (by
    rw [pow_succ]; nlinarith [h x m, h' x m, (abs_nonneg _).trans (h x m)])) (scale2 R).2.2
instance polyMul [Control S (Poly2 b f) i] [Control S (Poly2 b g) j] : Control S (Poly2 b fun x => f x * g x) (Nat.add 1 (Nat.add i j)) :=
  combine_pow (T := Poly2 b f) (U := Poly2 b g) fun R h h' => (Poly2 b _).mono (fun x m => (abs_mul _ _).trans_le (by
    rw [pow_add]; exact mul_le_mul (h x m) (h' x m) (abs_nonneg _) ((abs_nonneg _).trans (h x m)))) (scale2 R).1
instance polyPow [Control S (Poly2 b f) i] [Control S (Condition n) j] : Control S (Poly2 b fun x => f x ^ n) (Nat.add 1 (Nat.add i j)) :=
  combine_pow (T := Poly2 b f) (U := Condition n) fun R h h' => (Poly2 b _).mono (fun x m => (abs_pow _ _).trans_le (by
    rw [pow_mul]; exact pow_le_pow_left₀ (abs_nonneg _) (h x m) n)) ((Nat.mul_le_mul_left R h').trans (scale2 R).2.1)
instance natPolyCast [h : Control S (EndomorphismLevelData b u) i] : Control S (Poly2 b fun x => u x) i := h
instance polyId : Control S (Poly2 (· + 2) fun x : ℝ => x) 2 := poly_of_abs_le_base fun x m => by rw [abs_of_nonneg (by linarith)]; linarith
instance polyConst2 {a : ℝ} [Control S (Condition a) i] : Control S (Poly2 b fun _ => a) i := mono12 (T := Condition a) fun R h x m =>
  le_trans h (le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two m R))
theorem nat_poly_of_cast_eq [h : Control S (Poly2 b f) i] (e : ∀ x, (u x : ℝ) = f x) : Control S (EndomorphismLevelData b u) i := (congrArg (fun f => Control S (Poly2 b f) i) (funext e)).mpr h
theorem nat_poly_of_le [Control S (EndomorphismLevelData b v) i] (e : ∀ x, u x ≤ v x) : Control S (EndomorphismLevelData b u) i := mono12 (T := EndomorphismLevelData b v) fun _ h x m =>
  le_trans (by simpa using e x) (h x m)
instance natPolyAdd [Control S (EndomorphismLevelData b u) i] [Control S (EndomorphismLevelData b v) j] : Control S (EndomorphismLevelData b fun x => u x + v x) (Nat.add 1 (Nat.add i j)) :=
  nat_poly_of_cast_eq (h := polyAdd) fun _ => Nat.cast_add _ _
instance natPolyMul [Control S (EndomorphismLevelData b u) i] [Control S (EndomorphismLevelData b v) j] : Control S (EndomorphismLevelData b fun x => u x * v x) (Nat.add 1 (Nat.add i j)) :=
  nat_poly_of_cast_eq (h := polyMul) fun _ => Nat.cast_mul _ _
instance natPolyPow [Control S (EndomorphismLevelData b u) i] [Control S (Condition n) j] : Control S (EndomorphismLevelData b fun x => u x ^ n) (Nat.add 1 (Nat.add i j)) :=
  nat_poly_of_cast_eq (h := polyPow) fun _ => Nat.cast_pow _ _
instance natPolySub [Control S (EndomorphismLevelData b u) i] : Control S (EndomorphismLevelData b fun x => u x - v x) i := nat_poly_of_le fun _ => Nat.sub_le _ _
instance natPolyDiv [Control S (EndomorphismLevelData b u) i] : Control S (EndomorphismLevelData b fun x => u x / v x) i := nat_poly_of_le fun _ => Nat.div_le_self _ _
instance natPolyMax [Control S (EndomorphismLevelData b fun x => u x + v x) i] : Control S (EndomorphismLevelData b fun x => max (u x) (v x)) i :=
  nat_poly_of_le (v := fun x => u x + v x) fun _ => max_le le_self_add le_add_self
instance natPolyId : Control S (EndomorphismLevelData (↑) fun X : ℕ => X) 2 := poly_of_abs_le_base fun X _ => (Nat.abs_cast X).le
instance natPolyIdShifted : Control S (EndomorphismLevelData shiftedSize fun X : ℕ => X) 2 := poly_of_abs_le_base fun X _ => (Nat.abs_cast X).trans_le (le_add_of_nonneg_right zero_le_two)
instance instBlockFamily [Control S (Condition n) i] : Control S (EndomorphismLevelData b fun _ => n) i := polyConst2
instance polyGrowthRealGe {f : ℝ → ℝ} [Control S (Poly2 (fun x => x) f) i] : Control S (eventuallyBlock fun c => ∀ x : ℝ, 2 ≤ x → f x ≤ x ^ c) i :=
  mono12 (T := Poly2 (fun x => x) f) fun _ h _ m x l => (le_abs_self _).trans ((Poly2 (fun x => x) f).mono h m x l)
instance polyIdBase : Control S (Poly2 (fun x => x) fun x : ℝ => x) 2 := poly_of_abs_le_base fun x m => (abs_of_nonneg (zero_le_two.trans m)).le
theorem poly_congr [h : Control S (Poly2 b g) i] (e : ∀ x, f x = g x) : Control S (Poly2 b f) i := funext e ▸ h
instance polyNeg [Control S (Poly2 b f) i] : Control S (Poly2 b fun x => -f x) i := mono12 (T := Poly2 b f) fun _ h x m => (abs_neg _).trans_le (h x m)
instance polySub [Control S (Poly2 b fun x => f x + -g x) i] : Control S (Poly2 b fun x => f x - g x) i := poly_congr fun _ => sub_eq_add_neg _ _
section
open Polynomial
variable {p q : ℝ[X]} {r s : ℕ[X]} {a : ℝ}
instance [Control S (Poly2 b fun x => p.eval (f x) + q.eval (f x)) i] : Control S (Poly2 b fun x => (p + q).eval (f x)) i := poly_congr fun _ => eval_add
instance [Control S (Poly2 b fun x => p.eval (f x) * q.eval (f x)) i] : Control S (Poly2 b fun x => (p * q).eval (f x)) i := poly_congr fun _ => eval_mul
instance [Control S (Poly2 b fun x => p.eval (f x) ^ n) i] : Control S (Poly2 b fun x => (p ^ n).eval (f x)) i := poly_congr fun _ => eval_pow _
instance [Control S (Poly2 b f) i] : Control S (Poly2 b fun x => X.eval (f x)) i := poly_congr fun _ => eval_X
instance [Control S (Condition a) i] : Control S (Poly2 b fun x => (C a).eval (f x)) i := poly_congr (h := polyConst2) fun _ => eval_C
instance : Control S (Poly2 b fun x => (1 : ℝ[X]).eval (f x)) 2 := poly_congr (h := polyConst2) fun _ => eval_one
instance [Control S (Condition n) i] : Control S (Poly2 b fun x => (n : ℝ[X]).eval (f x)) i := poly_congr (h := polyConst2) fun _ => eval_natCast
instance [n.AtLeastTwo] [Control S (Condition n) i] : Control S (Poly2 b fun x => (OfNat.ofNat n : ℝ[X]).eval (f x)) i :=
  poly_congr (g := fun _ => n) (h := polyConst2) fun _ => eval_natCast
instance [Control S (EndomorphismLevelData b fun x => r.eval (u x) + s.eval (u x)) i] : Control S (EndomorphismLevelData b fun x => (r + s).eval (u x)) i := nat_poly_of_le fun _ => eval_add.le
instance [Control S (EndomorphismLevelData b fun x => r.eval (u x) * s.eval (u x)) i] : Control S (EndomorphismLevelData b fun x => (r * s).eval (u x)) i := nat_poly_of_le fun _ => eval_mul.le
instance [Control S (EndomorphismLevelData b fun x => r.eval (u x) ^ n) i] : Control S (EndomorphismLevelData b fun x => (r ^ n).eval (u x)) i := nat_poly_of_le fun _ => (eval_pow _).le
instance [Control S (EndomorphismLevelData b u) i] : Control S (EndomorphismLevelData b fun x => X.eval (u x)) i := nat_poly_of_le fun _ => eval_X.le
instance [Control S (Condition n) i] : Control S (EndomorphismLevelData b fun x => (C n).eval (u x)) i := nat_poly_of_le (v := fun _ => n) fun _ => eval_C.le
instance : Control S (EndomorphismLevelData b fun x => (1 : ℕ[X]).eval (u x)) 2 := nat_poly_of_le (v := fun _ => 1) fun _ => eval_one.le
instance [Control S (Condition n) i] : Control S (EndomorphismLevelData b fun x => (n : ℕ[X]).eval (u x)) i := nat_poly_of_le (v := fun _ => n) fun _ => eval_natCast.le
instance [n.AtLeastTwo] [Control S (Condition n) i] : Control S (EndomorphismLevelData b fun x => (OfNat.ofNat n : ℕ[X]).eval (u x)) i :=
  nat_poly_of_le (v := fun _ => n) fun _ => eval_natCast.le
end
instance instNatIterate {g : ℕ → ℕ} {a : ℕ} [Control S (EndomorphismLevelData shiftedSize g) i] [Control S (Condition (max n a)) j] :
    Control S (Condition (g^[n] a)) (Nat.add 1 (Nat.add 1 (Nat.add i j))) :=
  up (T := .of_dist_le2 fun M => g^[n] a ≤ (M + 2) ^ (M + 2)) (fun _ ⟨_, l, h⟩ => le_trans h (by gcongr; omega)) (x := combine_pow (T := EndomorphismLevelData shiftedSize g)
    (U := Condition (max n a)) fun R h h' => ⟨_, le_rfl, by
      have k : ∀ m, g^[m] a + 2 ≤ (R + 2) ^ (R + 2) ^ m := fun m => by
        induction m with
        | zero => simpa using le_of_max_le_right h'
        | succ m k =>
          have : g (g^[m] a) ≤ (g^[m] a + 2) ^ R := by
            have := (le_abs_self (g _ : ℝ)).trans (h (g^[m] a) (le_add_of_nonneg_left (Nat.cast_nonneg _)))
            rw [shiftedSize] at this; exact_mod_cast this
          rw [Function.iterate_succ_apply', pow_succ _ m, pow_mul]
          refine le_trans ?_ (Nat.pow_le_pow_left k _)
          rw [pow_add]
          have := Nat.mul_le_mul_left ((g^[m] a + 2) ^ R) (Nat.pow_le_pow_left (Nat.le_add_left 2 (g^[m] a)) 2)
          have := Nat.one_le_pow R (g^[m] a + 2) (Nat.succ_pos _)
          omega
      exact le_self_add.trans ((k n).trans (pow_le_pow_bound (by have := (scale2 R).2.2; omega) (pow_le_pow_bound le_rfl (le_of_max_le_left h'))))⟩)
end Control
def encodedChartWitness (f : ℕ → ℕ) : Prop := ExponentVector (eventuallyBlock fun c => ∀ X, 2 ≤ X → f X ≤ X ^ c) 0 Condition fun c => ∀ X, 2 ≤ X → f X ≤ X ^ c
def HasPolynomialGrowth2 (f : ℕ → ℕ) : Prop := ExponentVector (eventuallyBlock fun c => ∀ X, f X ≤ (X + 2) ^ c) 0 Condition fun c => ∀ X, f X ≤ (X + 2) ^ c
namespace encodedChartWitness
variable {u v : ℕ → ℕ}
theorem const (n : ℕ) : encodedChartWitness fun _ => n := of_exists ⟨n, fun _ h => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h n)⟩
theorem id2 : encodedChartWitness fun X => X := of_exists ⟨1, fun _ _ => (pow_one _).ge⟩
theorem mul (h : encodedChartWitness u) (h' : encodedChartWitness v) : encodedChartWitness fun X => u X * v X := let ⟨c, a⟩ := h.to_combined_input; let ⟨d, b⟩ := h'.to_combined_input
  of_exists ⟨c + d, fun X l => pow_add X c d ▸ Nat.mul_le_mul (a X l) (b X l)⟩
theorem pow (n : ℕ) (h : encodedChartWitness u) : encodedChartWitness fun X => u X ^ n := let ⟨c, a⟩ := h.to_combined_input
  of_exists ⟨c * n, fun X l => pow_mul X c n ▸ Nat.pow_le_pow_left (a X l) n⟩
theorem add (h : encodedChartWitness u) (h' : encodedChartWitness v) : encodedChartWitness fun X => u X + v X := let ⟨c, a⟩ := h.to_combined_input; let ⟨d, b⟩ := h'.to_combined_input
  of_exists ⟨c + d + 1, fun X l => by
    have a := (a X l).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right c d))
    have b := (b X l).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left d c))
    rw [pow_succ]; nlinarith⟩
end encodedChartWitness

end PureShimuraBounds2.WeightedTensor
