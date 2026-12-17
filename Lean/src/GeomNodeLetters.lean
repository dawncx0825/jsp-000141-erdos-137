import GeomNodeWarp

/- Separate the direct term U h, sent without perturbation, and the
   independent coefficients of the local letters and their conjugates.
   The same residual acts on the rows that have left the live sheet. -/
noncomputable section
namespace Erdos137.Relative.Hermite.Node
open Finset
variable {I α J : Type} [Fintype I] [Fintype J] (N : Node I)

def response (Z : I → I → Pol α) (n : ℕ) (u h v : I → Pol α) :=
  v - prodVec (matrix N.C) (N.loop Z (u + h + prodVec Z v) n)

def drive (Z : I → I → Pol α) (n : ℕ) (u : I → Pol α) :=
  -prodVec (matrix N.C) (N.loop Z u n)

def letter (Z : I → I → Pol α) (n : ℕ) (h v : Vec I) :=
  N.response Z n 0 (constants h) (constants v)

def gather (a : J → Pol α) (v : J → Vec I) : I → Pol α := ∑ j, a j • constants (v j)

private theorem sub_group {A : Type} [AddCommGroup A] (a b c d : A) :
    a - (b + c + d) = (a - (c + d)) + -b := by abel

theorem split_response (Z : I → I → Pol α) (n : ℕ) (d : I → Pol α) (L : Mat I)
    (x : I → Pol α) (a : J → Pol α) (h v : J → Vec I) :
    N.response Z n (signal d L x) (gather a h) (gather a v) =
      (∑ j, a j • N.letter Z n (h j) (v j)) + ∑ i, x i • N.drive Z n (source d L i) := by
  simp only [letter,response,drive,gather,signal_eq,prod_eq,loop_eq,zero_add,map_add,map_sum,
    map_smul,smul_sub,smul_neg,smul_add,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_neg_distrib]
  exact sub_group _ _ _ _

def side (U : Mat I) (Z : I → I → Pol α) (n : ℕ) (h v : Vec I) (k : I) : Pol α :=
  prodVec (matrix U) (prodVec Z (N.letter Z n h v)) k

theorem active (U L : Mat I) (Z : I → I → Pol α) (n : ℕ) (d x : I → Pol α)
    (a : J → Pol α) (h v : J → Vec I) (y : Vec I)
    (hh : constants y = gather a h) (hv : constants (bar y) = gather a v) (k : I) :
    prodVec (matrix U) (N.approx (incoming d Z) (signal d L x) y n) k =
      prodVec (matrix U) (constants y) k +
        (∑ j, N.side U (incoming d Z) n (h j) (v j) k * a j) +
          ∑ i, N.transmitted U L Z d n k i * x i := by
  rw [transfer_affine]
  congr 1
  have hr : N.response (incoming d Z) n 0 (constants y) (constants (bar y)) =
      ∑ j, a j • N.letter (incoming d Z) n (h j) (v j) := by
    have ht := N.split_response (incoming d Z) n d L 0 a h v
    have hz : signal d L 0 = 0 := by simp [signal_eq]
    simpa only [hz,Pi.zero_apply,zero_smul,sum_const_zero,add_zero,hh,hv] using ht
  change prodVec (matrix U) (0 + constants y + prodVec (incoming d Z)
    (N.response (incoming d Z) n 0 (constants y) (constants (bar y)))) k = _
  rw [hr,zero_add]
  simp only [side,prod_eq,map_add,map_sum,map_smul,Pi.add_apply,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul]
  congr 1
  exact sum_congr rfl fun _ _ => mul_comm _ _

def dormant (d z y : I → Pol α) : Pol α := ∑ i, z i * d i * y i

theorem idle (L : Mat I) (Z : I → I → Pol α) (n : ℕ) (d x z : I → Pol α)
    (a : J → Pol α) (h v : J → Vec I) :
    dormant d z (N.response Z n (signal d L x) (gather a h) (gather a v)) =
      (∑ j, dormant d z (N.letter Z n (h j) (v j)) * a j) +
        ∑ i, dormant d z (N.drive Z n (source d L i)) * x i := by
  rw [split_response]
  simp only [dormant,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_add,
    sum_add_distrib,mul_sum,sum_mul]
  congr 1 <;> rw [sum_comm] <;> exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

namespace Tri
variable [Fintype α] {w : α → ℝ} {U L : Mat I} (t : Tri w U L)

theorem side_bound (Z : I → I → Pol α) (n : ℕ) (h v : Vec I) (k : I) :
    High w (t.D k) (N.side U (incoming t.d Z) n h v k) := by
  simpa only [add_zero,side] using t.incoming_high Z
    (fun j => High.generic t.nonneg (N.letter (incoming t.d Z) n h v j)) k

theorem sent_bound (Z : I → I → Pol α) (n : ℕ) (z : I → Pol α) (i : I) :
    High w (t.D i) (dormant t.d z (N.drive Z n (source t.d L i))) := by
  refine High.sum fun j _ => ?_
  have hp := (prod_high t.nonneg (matrix N.C)
    (loop_high N t.nonneg Z (t.source_high i) n) j).neg
  simpa only [zero_add,drive,Pi.neg_apply] using (High.generic t.nonneg (z j * t.d j)).mul hp

theorem add_bound (z y : I → Pol α) (i : I) (hi : ∀ k, t.D i ≤ t.D k) :
    High w (t.D i) (dormant t.d z y) := by
  refine High.sum fun k _ => ?_
  simpa only [zero_add,add_zero] using ((High.generic t.nonneg (z k)).mul
    ((t.d_high k).weaken (hi k))).mul (High.generic t.nonneg (y k))

end Tri
end Erdos137.Relative.Hermite.Node
#print axioms Erdos137.Relative.Hermite.Node.active
#print axioms Erdos137.Relative.Hermite.Node.idle
#print axioms Erdos137.Relative.Hermite.Node.Tri.sent_bound
