/- Reading edition
Proves computability of the consecutive powerful pair counting constant by composing the
input function with 5j + 4 and applying arithmetic operations.
-/

module
public import P.Arithmetic.P.PowerfulPairAndCubefullGapBounds

@[expose] public section

namespace ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2

namespace PowerfulPairConstantComputable

theorem computable_nat_affine2 (a b : ℕ) : Computable fun j : ℕ => a * j + b :=
  (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const a) Primrec.id)
    (Primrec.const b)).to_comp

theorem computable_mul3 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun j => f j * g j :=
  Primrec.nat_mul.to_comp.comp hf hg

end PowerfulPairConstantComputable

open PowerfulPairConstantComputable in
theorem computable_powerful_pair_constant : PowerfulPairConstantComputable := by
  intro K hK
  have hk : Computable fun j : ℕ => K (5 * j + 4) := hK.comp (computable_nat_affine2 5 4)
  have hKSqComp : Computable fun j : ℕ => K (5 * j + 4) * K (5 * j + 4) := computable_mul3 hk hk
  have hProdComp := computable_mul3 hKSqComp hKSqComp
  have h := computable_mul3 (computable_mul3 (Computable.const 16) hProdComp) (computable_nat_affine2 10 11)
  refine h.of_eq fun j => ?_
  simp only [powerfulPairCountConstant]
  ring

end ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2
