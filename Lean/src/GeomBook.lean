import GeomSheetTarget
import GeomFilteredPort
import GeomTariffColumn

/- Matching the actual cost coordinates. Each path of the OAI grid
   has n+1 occupied slots and one terminal. The terminal is included
   in the logarithmic radius and in the entropy balance. -/
noncomputable section
namespace Erdos137.Relative.Multiplex.Clock
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor WindowPrice WindowPrice.Mux Finset Joint Real
open scoped Classical BigOperators
variable {D E X : Type} [Field E] [Fintype D] [DecidableEq D] {A : Env X}
  (P : Mux E A Unit D 1) (g : Factor) {n : ℕ}

def p (f : Path D n) (j : Fin (n+1+1)) :=
  (P.win f.1).cut.I.mass / (bandAt ((P.grid g n).base f) j.val).lo

def q (i : D) := (P.win i).cut.I.mass / (P.base i).hi

theorem p_zero (f : Path D n) : p P g f 0 = (P.grid g n).weight f := by
  simp only [p,Fin.val_zero,bandAt_zero]
  rfl

theorem p_left (f : Path D n) (j : Fin (n+1)) :
    p P g f j.castSucc = (P.factor g (page f j)).val * P.weight f.1 := by
  rw [p,Fin.val_castSucc,band_eq P g f j]
  simp [stretch,weight,div_eq_mul_inv]
  ring

theorem p_right (f : Path D n) (j : Fin (n+1)) :
    p P g f j.succ = (P.factor g (page f j)).val * q P f.1 := by
  rw [p,Fin.val_succ,lo_succ,band_eq P g f j]
  simp [stretch,q,div_eq_mul_inv]
  ring

theorem p_last (f : Path D n) :
    p P g f (Fin.last (n+1)) = tip P g n f * q P f.1 :=
  p_right P g f (Fin.last n)

def low (L : WindowProtocol D n → D → ℝ) (f : Path D n) : Fin (n+1+1) → ℝ :=
  Fin.lastCases (motive := fun _ => ℝ) (log (p P g f (Fin.last (n+1))) / 2)
    (fun j => L (page f j) f.1)

def high (U : WindowProtocol D n → D → ℝ) (C : ℝ) (f : Path D n) : Fin (n+1+1) → ℝ :=
  Fin.cases (motive := fun _ => ℝ) C (fun j => U (page f j) f.1)

def radius (L U : WindowProtocol D n → D → ℝ) (C : ℝ) (f : Path D n) :=
  low P g L f + high U C f

def rowFee (L U : WindowProtocol D n → D → ℝ) (s : WindowProtocol D n) (i : D) :=
  edgeFee ((P.factor g s).val * P.weight i) ((P.factor g s).val * q P i) (L s i) (U s i)

def boundary (i : D) (s : Factor) := (1-eulerMascheroniConstant) * (s.val * q P i) / 2

theorem path_balance (L U : WindowProtocol D n → D → ℝ) (C : ℝ) (f : Path D n) :
    tip P g n f * q P f.1 / 2 -
      (∑ j, p P g f j * radius P g L U C f j) +
      PowerPrice.G (exp (-2*C)) (0,(P.grid g n).weight f) =
    (∑ j, rowFee P g L U (page f j) f.1) +
      (1-eulerMascheroniConstant) * (tip P g n f * q P f.1) / 2 + exp (-2*C) / 2 := by
  have h := column (p P g f) (low P g L f) (high U C f) C
    (by simp [low]) (by simp [high])
  rw [p_zero,p_last] at h
  simp only [low,high,Fin.lastCases_castSucc,Fin.cases_succ,p_left,p_right] at h
  exact h

theorem unwind (a : WindowProtocol D n → D → ℝ) :
    (∑ f : Path D n, ∑ j, a (page f j) f.1) = ∑ s, ∑ i, a s i := by
  rw [Fintype.sum_sigma,sum_comm (f := a)]
  refine sum_congr rfl fun i _ => ?_
  rw [← (line i).sum_comp (fun s => a s i),Fintype.sum_prod_type_right]
  rfl

theorem book (L U : WindowProtocol D n → D → ℝ) (C : ℝ) :
    (∑ f : Path D n, tip P g n f * q P f.1 / 2) -
      (∑ f : Path D n, ∑ j, p P g f j * radius P g L U C f j) +
      markerFee (P.grid g n) C =
    (∑ s, ∑ i, rowFee P g L U s i) +
      (∑ f : Path D n, (1-eulerMascheroniConstant) * (tip P g n f * q P f.1) / 2) +
      (Fintype.card (Path D n) : ℝ) * (exp (-2*C) / 2) := by
  have h := sum_congr (s₁ := univ) rfl (fun f _ => path_balance P g L U C f)
  rw [sum_add_distrib,sum_sub_distrib,sum_add_distrib,sum_add_distrib,unwind,
    sum_const,card_univ,nsmul_eq_mul] at h
  exact h

theorem radial (ρ : Routing.Radii (P.grid g n)) (κ : ℝ) :
    Routing.radialCost (P.grid g n) κ ρ =
      -κ * (∑ f : Path D n, ∑ j, p P g f j * ρ f j) := by
  unfold Routing.radialCost
  simp only [Finset.mul_sum,← mul_assoc,neg_mul]
  rfl

end Erdos137.Relative.Multiplex.Clock
#print axioms Erdos137.Relative.Multiplex.Clock.book
#print axioms Erdos137.Relative.Multiplex.Clock.radial
