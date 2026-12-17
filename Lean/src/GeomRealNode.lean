import GeomBlocksInv
import GeomNodeNorm

/- The two real triangular factors give an actual Hermite.Node.
   Strictness follows from a left inverse for the transmitted matrix. -/
noncomputable section
namespace Erdos137.Relative.Joint.Endpoint.Split
open Finset Matrix Hermite
open scoped Classical Matrix ComplexConjugate
variable {I : Type} [Fintype I] {P : Endpoint I} (s : P.Split)

def embed (A : Matrix I I ℝ) : Mat I := fun i j => A i j

omit [Fintype I] in
theorem flip_embed (A : Matrix I I ℝ) : Hermite.flip (embed A) = embed A := by
  ext i j; simp [Hermite.flip,embed]

theorem act_mul (A B : Matrix I I ℝ) (x : Vec I) :
    run (embed (A*B)) x = run (embed A) (run (embed B) x) := by
  funext i
  simp only [run_act,Hermite.act,embed,Matrix.mul_apply,Complex.ofReal_sum,Complex.ofReal_mul,
    sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem act_add (A B : Matrix I I ℝ) (x : Vec I) :
    run (embed (A+B)) x = run (embed A) x + run (embed B) x := by
  funext i; simp [run_act,Hermite.act,embed,add_mul,sum_add_distrib]

theorem act_neg (A : Matrix I I ℝ) (x : Vec I) :
    run (embed (-A)) x = -(run (embed A) x) := by
  funext i; simp [run_act,Hermite.act,embed]

theorem act_one (x : Vec I) : run (embed 1) x = x := by
  funext i
  simp [run_act,Hermite.act,embed,Matrix.one_apply,apply_ite Complex.ofReal]

theorem act_transpose (A : Matrix I I ℝ) (x y : Vec I) :
    dot (run (embed A) x) y = dot x (run (embed Aᵀ) y) := by
  simp only [dot,run_act,Hermite.act,embed,transpose_apply,mul_sum,sum_mul,Complex.re_sum]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  congr 1; ring

theorem act_bar (A : Matrix I I ℝ) (x : Vec I) :
    run (embed A) (bar x) = bar (run (embed A) x) := by
  simpa only [flip_embed,bar_bar] using run_flip (embed A) (bar x)

theorem isometry (x y : Vec I) :
    dot (run (embed s.C) x) (run (embed s.C) y) +
    dot (run (embed s.T) x) (run (embed s.T) y) = dot x y := by
  rw [act_transpose,act_transpose s.T,← dot_add_r,← act_mul,← act_mul,
    ← act_add,s.jacobi,act_one]

theorem contracting : Strict (embed s.C) := by
  intro x hx
  have ht : run (embed s.T) x ≠ 0 := by
    intro h
    apply hx
    rw [← act_one x,← s.T_left,act_mul,h,map_zero]
  have he := s.isometry x (bar x)
  rw [act_bar,act_bar,dot_bar,dot_bar,dot_bar] at he
  have hp : 0 < energy (run (embed s.T) x) := by
    rw [← size_sq]; exact sq_pos_of_pos (size_pos ht)
  rw [energy,dot_bar] at hp
  simp only [run_act] at he hp
  linarith only [hp,he]

def node : Node I where
  C := embed s.C
  T := embed s.T
  sym i j := congrArg (fun x : ℝ => (x : ℂ)) (congrArg (fun A : Matrix I I ℝ => A j i) s.C_symm)
  strict := s.contracting
  gram x y := by
    rw [flip_embed,flip_embed]
    linarith only [s.isometry x y]

def Coherent (x : Vec I) := ∀ i j, P.D.block i j →
  if s.pos i ↔ s.pos j then x i = x j else x i = conj (x j)

theorem local_eq (x : Vec I) :
    s.node.localCost (run (embed s.V) x) =
    dot x (run (embed (s.Vᵀ * s.V)) (bar x)) + dot x (run (embed (s.Vᵀ * s.X)) x) := by
  have hc : s.C * s.V = -s.X := by rw [C,Matrix.neg_mul,Matrix.mul_assoc,s.UV,Matrix.mul_one]
  change energy _ - dot _ (run (embed s.C) _) = _
  rw [energy,← act_bar,act_transpose,← act_mul,← act_mul,hc,act_neg]
  have h (y z : Vec I) : dot y (-z) = -dot y z := by simp [dot]
  rw [h,sub_neg_eq_add,act_transpose,← act_mul]

theorem local_energy {x : Vec I} (h : s.Coherent x) :
    s.node.localCost (run (embed s.V) x) = ∑ i, P.m i * ‖x i‖^2 := by
  rw [s.local_eq]
  simp only [dot,run_act,Hermite.act,embed,mul_sum,Complex.re_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have hm : (∑ j, P.metric i j) = P.m i := by
    simpa [mulVec,dotProduct] using congrFun P.row_sum i
  rw [← hm,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  have key (a : ℝ) (z : ℂ) : (z * (a * conj z)).re = a * ‖z‖^2 := by
    rw [mul_left_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]
    rw [← Complex.ofReal_mul,Complex.ofReal_re]
  rw [s.VV,s.VX]
  by_cases hm' : P.metric i j = 0
  · simp [hm']
  have he := h i j (P.within_metric hm')
  split_ifs at he ⊢ with a
  · simp [bar,← he,key]
  · have he' : x j = conj (x i) := by rw [he]; simp
    simp [he',key]

end Erdos137.Relative.Joint.Endpoint.Split
#print axioms Erdos137.Relative.Joint.Endpoint.Split.node
#print axioms Erdos137.Relative.Joint.Endpoint.Split.local_energy
