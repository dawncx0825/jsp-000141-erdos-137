import ScalarStage
import ScalarLane

namespace Erdos137.Scalar.Frame
open Module NumberField Finset Sink Setting Filter Topology
open scoped Classical
noncomputable section
variable {E S C X : Type} [Field E] {m d N w k : ℕ}
  {T D : ℕ → Request S C X}

abbrev Panel (m k : ℕ) := Fin m × Fin (6*k+3)

variable (L : ∀ i : Fin m, Lane E (T i) (D i) w k)
  (F : (Fin m → E) →ₗ[E] (Space E N × (Fin m → E)))

def pack (i : Fin m) : (Panel m k → E) →ₗ[E] Lane.Deck E k :=
  LinearMap.pi fun j => LinearMap.proj (i,j)

def startPorts (x : Panel m k → E) (i : Fin m) := (L i).send (pack i x)

def live : (Panel m k → E) →ₗ[E] (Fin m → E) where
  toFun x i := (startPorts L x i).1.2
  map_add' x y := by ext i; simp [startPorts]
  map_smul' c x := by ext i; simp [startPorts]

def finish (x : Panel m k → E) (i : Fin m) :=
  let t := startPorts L x i
  (L i).receive (t.1.1,(F (live L x)).2 i,t.2)

def finishLin (i : Fin m) : (Panel m k → E) →ₗ[E] Lane.Deck E k :=
  let t := (L i).send.toLinearMap.comp (pack i)
  let a := (LinearMap.fst E _ _).comp ((LinearMap.fst E _ _).comp t)
  let c := (LinearMap.snd E _ _).comp t
  let b := (LinearMap.proj i).comp ((LinearMap.snd E _ _).comp (F.comp (live L)))
  (L i).receive.toLinearMap.comp (a.prod (b.prod c))

def panelMap : (Panel m k → E) →ₗ[E] (Space E N × (Panel m k → E)) :=
  ((LinearMap.fst E _ _).comp (F.comp (live L))).prod
    (LinearMap.pi fun i => (LinearMap.proj i.2).comp (finishLin L F i.1))

theorem panel_at (x : Panel m k → E) (i : Fin m) (j : Fin (6*k+3)) :
    (panelMap L F x).2 (i,j) = finish L F x i j := rfl

theorem fieldSq_nonneg {I : Type} [Fintype I] (v : InfinitePlace E) (x : I → E) :
    0 ≤ fieldSq v x := sum_nonneg fun _ _ => _root_.sq_nonneg _

theorem cost_nonneg {I : Type} [Fintype I] (v : InfinitePlace E)
    (B : Matrix I I ℂ) (x : I → E) : 0 ≤ cost v B x := sq_nonneg _

theorem panel_ineq (k d : ℕ) (a b c t u l x : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hi : a+t+b ≤ 4^(4*k+2)*x) (hm : c+u ≤ 4^(d+2)*t)
    (ho : l ≤ 4^(2*k)*(a+(u+b))) :
    c+l ≤ 4^(6*k+d+4)*x := by
  have hu := mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4)
    (n:=2*k)) hc
  have hv := mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4)
    (n:=d+2)) (add_nonneg ha hb)
  rw [show 6*k+d+4 = 2*k+(d+2)+(4*k+2) by omega,pow_add,pow_add,mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hi (by positivity))
  rw [mul_assoc]
  exact (show c+l ≤ 4^(2*k)*(c+u+(a+b)) by linarith only [hu,ho]).trans
    (mul_le_mul_of_nonneg_left (by linarith only [hv,hm]) (by positivity))

theorem panel_bound (v : InfinitePlace E) (B : Matrix (Fin (2*N+1)) (Fin (2*N+1)) ℂ)
    (hF : ∀ x, cost v B (F x).1 + fieldSq v (F x).2 ≤ 4^(d+2)*fieldSq v x)
    (x : Panel m k → E) :
    cost v B (panelMap L F x).1 + fieldSq v (panelMap L F x).2 ≤
      4^(6*k+d+4)*fieldSq v x := by
  have hi := sum_le_sum (s:=univ) fun i _ => (L i).send_le v (pack i x)
  have ho := sum_le_sum (s:=univ) fun i _ =>
    (L i).receive_le v (startPorts L x i).1.1 ((F (live L x)).2 i) (startPorts L x i).2
  rw [sum_add_distrib,sum_add_distrib,← mul_sum] at hi
  rw [← mul_sum,sum_add_distrib,sum_add_distrib] at ho
  have hh : ∑ i, fieldSq v (pack i x) = fieldSq v x := by
    unfold fieldSq
    rw [Fintype.sum_prod_type]
    rfl
  rw [hh] at hi
  have hg : ∑ i, fieldSq v (finish L F x i) = fieldSq v (panelMap L F x).2 := by
    unfold fieldSq
    rw [Fintype.sum_prod_type]
    rfl
  rw [← hg]
  exact panel_ineq k d _ _ _ _ _ _ _ (sum_nonneg fun _ _ => fieldSq_nonneg _ _)
    (sum_nonneg fun _ _ => fieldSq_nonneg _ _) (cost_nonneg _ _ _) hi (hF (live L x)) ho

end
end Erdos137.Scalar.Frame
