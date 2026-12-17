import ScalarFramePriorBacklink
namespace Erdos137.Scalar.Frame.Cold.Prior
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Real
open scoped Classical BigOperators
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {X Y Z : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
  [Finite Z] [Nonempty Z] {A : Env X} {B : Env Y} {C : Env Z}

  {i j k : ℝ}

structure Gauge (A : Env X) where
  Z : Type
  x : X → Z
  intercept : ℝ
  slope : ℝ

def Gauge.read (g : Gauge A) (L : Series u) (s : ℝ) : Read L (fun _ => A) :=
  Read.tap (up (g.intercept + s*g.slope)) (fun _ => g.x)

theorem Gauge.mid (g : Gauge A) (hs : i+k = 2*j) :
    Read.Interp (1/2) (g.read L i) (g.read L k) (g.read L j) := by
  refine Read.interp_tap _ ?_
  rw [← up_mul,← up_mul,← up_add]
  congr 1
  linear_combination -g.slope/2 * hs

structure Ramp (L : Series u) (A : Env X) where
  fixed : Read L (fun _ => A)
  n : ℕ
  terms : Fin n → Gauge A

namespace Ramp
variable (p : Ramp L A)
def read (s : ℝ) := p.fixed ⊔ univ.sup (fun i => (p.terms i).read L s)

theorem mid (hs : i+k = 2*j) :
    Read.Interp (1/2) (p.read i) (p.read k) (p.read j) :=
  (Read.interp_refl _ _).sup (Read.interp_finset_sup fun _ _ => Gauge.mid _ hs)

theorem twice (hs : i+k = 2*j) :
    (p.read j).cost + (p.read j).cost ≤ (p.read i).cost + (p.read k).cost := by
  have h := (p.mid hs).cost ⟨by norm_num, by norm_num⟩
  refine (add_le_add h h).trans_eq ?_
  rw [add_add_add_comm,← add_smul,← add_smul]
  norm_num
end Ramp

theorem extrapolate (α β γ δ : Asymptotic u) (z : Asymptotic u)
    (h₁ : z+z ≤ α+β) (h₂ : δ+δ ≤ z+γ) :
    δ+δ+(δ+δ) - (γ+γ) - β ≤ α := by
  rw [sub_le_iff_le_add,sub_le_iff_le_add]
  refine (add_le_add h₂ h₂).trans ?_
  rw [add_add_add_comm]
  exact add_le_add h₁ le_rfl

theorem gradient (p : Ramp L A) (q : Ramp L B) {s b c first second third : ℝ}
    (transfer : (q.read s).cost ≤ (p.read s).cost)
    (upper : (p.read (2*s)).cost ≤ Asymptotic.const u (b+2*s*c+second))
    (reverse : (q.read (-s)).cost ≤ Asymptotic.const u (b-s*c+third))
    (initial : Asymptotic.const u (b+first) ≤ (q.read 0).cost) :
    Asymptotic.const u (b + 4*first - 2*third - second) ≤ (p.read 0).cost := by
  have h₁ := (p.twice (i:=0) (k:=2*s) (j:=s) (by ring)).trans (add_le_add le_rfl upper)
  have h₂ := (add_le_add initial initial).trans
    ((q.twice (i:=s) (k:= -s) (j:=0) (by ring)).trans (add_le_add transfer reverse))
  refine le_trans ?_ (extrapolate _ _ _ _ _ h₁ h₂)
  simp only [← map_add,← map_sub,Asymptotic.const_le]
  exact (by ring : _ = _).le

end
end Erdos137.Scalar.Frame.Cold.Prior
