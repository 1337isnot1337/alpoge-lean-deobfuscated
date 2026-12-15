/- Reading edition
Builds ultrapowers along a hyperfilter on ℕ, lifts families of ring maps to them, and
proves injectivity of induced polynomial maps and of evaluation at transcendental
sequences.
-/

import Mathlib

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.curve2.ValuedField2

open Filter Polynomial

abbrev ultrapower (β : Type) : Type := Germ ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) β

variable {A B : Type}

def ultraMap [Semiring A] [Semiring B] (φ : ℕ → A →+* B) : ultrapower A →+* ultrapower B where
  toFun g := Germ.map₂ (fun (ψ : A →+* B) a => ψ a) (φ : ultrapower (A →+* B)) g
  map_one' := congrArg (fun g : ℕ → B => (g : ultrapower B)) (funext fun n => map_one (φ n))
  map_mul' a b := Germ.inductionOn₂ a b fun a b =>
    congrArg (fun g : ℕ → B => (g : ultrapower B)) (funext fun n => map_mul (φ n) (a n) (b n))
  map_zero' := congrArg (fun g : ℕ → B => (g : ultrapower B)) (funext fun n => map_zero (φ n))
  map_add' a b := Germ.inductionOn₂ a b fun a b =>
    congrArg (fun g : ℕ → B => (g : ultrapower B)) (funext fun n => map_add (φ n) (a n) (b n))

theorem ultraMap_coe [Semiring A] [Semiring B] (φ : ℕ → A →+* B) (a : ℕ → A) :
    ultraMap φ (a : ultrapower A) = ((fun n => φ n (a n) : ℕ → B) : ultrapower B) := rfl

def constantGerm (A : Type) [Semiring A] : A →+* ultrapower A :=
  (Germ.coeRingHom _).comp (Pi.constRingHom ℕ A)

theorem constant_germ_apply [Semiring A] (a : A) : constantGerm A a = ((fun _ => a : ℕ → A) : ultrapower A) := rfl

theorem ultraMap_injective [Semiring A] [Semiring B] (φ : ℕ → A →+* B)
    (h : ∀ n, Function.Injective (φ n)) : Function.Injective (ultraMap φ) := by
  intro a b
  refine Germ.inductionOn₂ a b fun a b hab => ?_
  rw [ultraMap_coe, ultraMap_coe, Germ.coe_eq] at hab
  exact Germ.coe_eq.mpr (hab.mono fun n hn => h n hn)

theorem coe_div2 {F : Type} [Field F] (a b : ℕ → F) :
    ((fun n => a n / b n : ℕ → F) : ultrapower F) = (a : ultrapower F) / b := rfl

theorem infinite_of_coe_eq {a b : ℕ → A} (h : (a : ultrapower A) = b) : {n | a n = b n}.Infinite :=
  fun hf => hf.notMem_hyperfilter (Germ.coe_eq.mp h)

def polyToUltraPoly (A : Type) [CommSemiring A] : (ultrapower A)[X] →+* ultrapower A[X] :=
  eval₂RingHom (ultraMap fun _ => C) (constantGerm _ X)

theorem coeff_polyToUltraPoly [CommSemiring A] (p : (ultrapower A)[X]) (k : ℕ) :
    Germ.map (fun q : A[X] => q.coeff k) (polyToUltraPoly A p) = p.coeff k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, coeff_add, ← hp, ← hq]
    refine Germ.inductionOn₂ (polyToUltraPoly A p) (polyToUltraPoly A q) fun a b => ?_
    exact congrArg (fun g : ℕ → A => (g : ultrapower A)) (funext fun n => coeff_add _ _ _)
  | monomial m a =>
    refine Germ.inductionOn a fun a => ?_
    rw [polyToUltraPoly, coe_eval₂RingHom, eval₂_monomial, ultraMap_coe, constant_germ_apply, ← Germ.coe_pow,
      ← Germ.coe_mul, Germ.map_coe, coeff_monomial]
    by_cases hk : m = k
    · subst hk
      simp only [↓reduceIte]
      exact congrArg (fun g : ℕ → A => (g : ultrapower A)) (funext fun n => by simp)
    · simp only [hk, ↓reduceIte]
      exact congrArg (fun g : ℕ → A => (g : ultrapower A)) (funext fun n => by simp [coeff_X_pow, Ne.symm hk])

theorem polyToUltraPoly_injective [CommRing A] : Function.Injective (polyToUltraPoly A) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  ext k
  rw [← coeff_polyToUltraPoly, hp, Polynomial.coeff_zero]
  exact congrArg (fun g : ℕ → A => (g : ultrapower A)) (funext fun _ => Polynomial.coeff_zero k)

theorem ultraEval_injective_of_transcendental {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] (t : ℕ → F)
    (ht : ∀ n, Transcendental Ω (t n)) :
    Function.Injective (eval₂RingHom (ultraMap fun _ => algebraMap Ω F) (t : ultrapower F)) := by
  have he : eval₂RingHom (ultraMap fun _ => algebraMap Ω F) (t : ultrapower F) =
      (ultraMap fun n => eval₂RingHom (algebraMap Ω F) (t n)).comp (polyToUltraPoly Ω) := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · refine Germ.inductionOn a fun a => ?_
      simp [polyToUltraPoly, ultraMap_coe]
    · simp [polyToUltraPoly, constant_germ_apply, ultraMap_coe]
  rw [he]
  refine (ultraMap_injective _ fun n => ?_).comp polyToUltraPoly_injective
  have := transcendental_iff_injective.mp (ht n)
  exact fun a b h => this (by simpa [aeval_def] using h)

end ArithmeticCore.ValuedFunctionFields.curve2.ValuedField2
