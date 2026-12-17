import ScalarFrameCarryPortable
import ScalarFrameCarryActual
import ScalarFrameCarryInput
namespace Erdos137.Scalar.Frame.Cold.Prior.Carry
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Shadow
open Real (log)
open scoped Classical BigOperators
noncomputable section
variable {K X Y Z : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
  {L : ScaledModel v κ} [Finite X] [Nonempty X] {A : Env X} {P : Shadow.Stage K A} 
  [Finite Z] [Nonempty Z] {B : Env Z} {Q : Shadow.Stage K B} {e : X ≃ Z}
  {s b c : ℝ}




namespace Gradient
def far (g : Gradient) (H : ℝ) : Gradient where
  base := g.base+H
  depth := g.depth
  step := 2*g.step
  bonus := g.bonus
  slack := 2*g.slack
  span := 2*g.span
  pos := g.pos
  pos' := by linarith only [g.pos,g.pos']
  slack_pos := by linarith only [g.slack_pos]

def back (g : Gradient) (H : ℝ) : Gradient := {g with base:=g.base+H+g.span}
end Gradient

namespace Column
variable (r : Column X) {W : World L.series} (H : ℝ) (z : W.Val (fun _ => X))

def Far : Prop :=
  ∃ (I : Type) (_ : Fintype I) (p : Terms I) (x : W.Val (fun _ => I → r.s.Trunc r.n)),
    Terms.Ready W (r.g.far H) 0 p r.C x ∧
    Linked W r.C r.t (fun j w => r.raw (z j w))
      (fun i w => p.total (r.s.cut r.n r.s.T) (x i w))

def Back : Prop :=
  ∃ (I : Type) (_ : Fintype I) (p : Terms I) (x : W.Val (fun _ => I → r.s.Trunc r.n)),
    Terms.Rising W (r.g.back H) 0 r.n p r.C x ∧
    Linked W r.C r.t (fun i w => p.fieldEval (r.s.base r.pos) r.n (x i w))
      (fun i w => r.clean (z i w))

omit [Finite X] [Nonempty X] in
theorem far_at (h : r.Far H (W:=W) z) (hh : r.h + 2*r.g.depth*r.g.slack ≤ H)
    (j : Fin r.n) :
    W.At (up (r.g.base+r.h+2*r.g.span*r.degree j))
      (fun l w => (r.s.slice j.isLt).proj (r.raw (z l w))) := by
  obtain ⟨I,_,p,x,hx,hy⟩ := h
  have he := r.tilt j
  have hv := mul_nonneg (r.g.pos.trans r.g.pos') (Nat.cast_nonneg j.val : (0:ℝ) ≤ j.val)
  refine Terms.literal (r.s.slice j.isLt) hx ?_ hy ?_
  · simp only [Gradient.far]; linarith only [he,hh]
  linarith only [he,hv,r.hot]

omit [Finite X] [Nonempty X] in
theorem back_at (h : r.Back H (W:=W) z) (hh : r.h + 2*r.g.depth*r.g.slack ≤ H)
    (ht : r.g.base+r.h+r.g.span ≤ r.t) (j : Fin r.n) :
    W.At (up (r.g.base+r.h+(-r.g.span)*r.degree j))
      (fun l w => r.clean (z l w) j) := by
  obtain ⟨I,_,p,x,hx,hy⟩ := h
  have he := r.tilt j
  have hv := mul_nonneg (Nat.cast_nonneg r.g.depth : (0:ℝ) ≤ r.g.depth) r.g.slack_pos
  have hm := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr j.isLt.le) (r.g.pos.trans r.g.pos')
  refine Terms.independent hx j ?_ hy ?_
  · simp only [Gradient.temp,Gradient.back,Nat.cast_zero,sub_zero,pow_zero,mul_one,
      Nat.cast_sub j.isLt.le,Bool.false_eq_true,ite_false,add_zero]
    linarith only [he,hh,hv,r.width]
  linarith only [he,hm,ht,r.width]
end Column

end
end Erdos137.Scalar.Frame.Cold.Prior.Carry
namespace Erdos137.Scalar.Frame.Cold.Prior.Carry
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Shadow
open Real (log)
open scoped Classical BigOperators
noncomputable section
variable {K X Y Z : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
  {L : ScaledModel v κ} [Finite X] [Nonempty X] {A : Env X} {P : Shadow.Stage K A} 
  [Finite Z] [Nonempty Z] {B : Env Z} {Q : Shadow.Stage K B} {e : X ≃ Z}
  {s b c : ℝ}



namespace Twin.Mounted
variable {t : Twin P Q L e} {I : Type} [Fintype I]
  {a : Rows X} {V : Read L.series (fun _ => P.env)}
  {F : Forest L Q.env} {u H : ℝ}
structure Plan (m : Mounted t s) (ha : a.env = A) (T : Tilt a) (c : I → Column t.q.work.Y)
    (V : Read L.series (fun _ => P.env)) (F : Forest L Q.env) (u H : ℝ) where
  positive : 0 ≤ H
  width : 0 ≤ u
  shift : 2*u ≤ s
  base : ∀ i, (c i).g.base = s
  common : ∀ i, (c i).g.span = u
  visible : ∀ i, (c i).g.base + (c i).h + (c i).g.span ≤ (c i).t
  headroom : ∀ i, (c i).h + 2*(c i).g.depth*(c i).g.slack ≤ H
  literal : t.Literal c V
  clean : t.Pure c F.observations
  paired : ∀ i, (c i).Paired (m.solid.r.shared ha T.slope)
  far : ∀ (W : World L.series) (z : W.Val (fun _ => t.q.work.Y)),
    m.solid.r.Pins (a:=a) (T.high s H u) W z → ∀ i, (c i).Far H (W:=W) z
  back : ∀ (W : World L.series) (z : W.Val (fun _ => t.q.work.Y)),
    m.solid.r.Pins (a:=a) (T.back s H u) W z → ∀ i, (c i).Back H (W:=W) z

namespace Plan
variable {m : Mounted t s} {ha : a.env = A} {T : Tilt a} {c : I → Column t.q.work.Y}

def endpoints (p : m.Plan ha T c V F u H) : t.Endpoints c m.solid.r ha T.slope V F u where
  positive := (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) p.width).trans p.shift
  base := p.base
  common := p.common
  paired := p.paired
  literal := p.literal
  clean := p.clean
  high := T.high s H u
  back := T.back s H u
  nnHigh i := (T.nn p.positive p.width p.shift i).1
  nnBack i := (T.nn p.positive p.width p.shift i).2
  first := by
    refine m.solid.r.raw_cover ha T.slope c ?_ ?_
    · intro i; unfold Tilt.high; linarith only [p.positive]
    intro W z hz i j
    have hh := (c i).far_at H z (p.far W z hz i) (p.headroom i) j
    rw [p.common] at hh
    exact hh
  last := by
    refine m.solid.r.field_cover ha T.slope c ?_ ?_
    · intro i; unfold Tilt.back; linarith only [p.positive]
    intro W z hz i j
    have hh := (c i).back_at H z (p.back W z hz i) (p.headroom i) (p.visible i) j
    rw [p.common] at hh
    exact hh

theorem bill (p : m.Plan ha T c V F u H) {M x y : ℝ}
    (hf : M - x ≤ F.low - Q.base) (hm : charge a (fun _ => H) ≤ M+y) :
    P.base + M - (4*x + 3*y + 6*P.err + 7*Q.err) ≤ p.endpoints.receipt.bound :=
  p.endpoints.bill hf hm (fun i => (T.balance s H u i).le)
end Plan
end Twin.Mounted

end
end Erdos137.Scalar.Frame.Cold.Prior.Carry
namespace Erdos137.Scalar.Frame.Cold.Prior.Carry
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Shadow
open Real (log)
open scoped Classical BigOperators
noncomputable section
variable {K X Y Z : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
  {L : ScaledModel v κ} [Finite X] [Nonempty X] {A : Env X} {P : Shadow.Stage K A} 
  [Finite Z] [Nonempty Z] {B : Env Z} {Q : Shadow.Stage K B} {e : X ≃ Z}
  {s b c : ℝ}




theorem charge_same (D : Rows X) (J : Sector) (h : ℝ) (ht : ∀ i, D.tag i = J) :
    charge D (fun _ => h) = J.mass * h * log (Nat.card X) := by
  rw [Nat.card_congr D.equiv,Nat.card_pi,Nat.cast_prod,Real.log_prod]
  · simp only [charge,ht,Finset.mul_sum]
  exact fun i _ => Nat.cast_ne_zero.mpr Nat.card_pos.ne'

theorem charge_pi {I : Type} [Fintype I] {Y : I → Type} (r : ∀ i, Rows (Y i)) (h : ℝ) :
    charge (Rows.pi r) (fun _ => h) = ∑ i, charge (r i) (fun _ => h) := by
  change (∑ j : Σ i, (r i).ι, ((r j.1).tag j.2).mass * h * log (Nat.card ((r j.1).α j.2))) = _
  rw [Fintype.sum_sigma]
  rfl

namespace Pool.Kit
open Erdos137.Up
variable [IsGalois ℚ K] {J : Type} [Fintype J] {Z n d : ℕ} {T : Finset (FinPlace K)}
  {v : FinPlace K} {C ε : ℝ} (r : Kit T v J Z n d C ε) (l : Leaves J Z) (a b : ℕ) (S : Sector)

def letters (r : Kit T v J Z n d C ε) (l : Leaves J Z) (a b : ℕ) (S : Sector) : Rows (Symbols (d:=d) l v T n a b) where
  ι := Σ i, Fin (extent l T n d a b i)
  α u := Local.FieldAt (r.ctx.v u.1)
  tag _ := S
  equiv := (r.digits l a b).trans (Equiv.piCurry
    (fun (i : Places T) (_ : Fin (extent l T n d a b i)) => Local.FieldAt (r.ctx.v i))).symm

theorem letters_env : (r.letters l a b S).env = Env.atom S _ := by
  apply Env.ext
  intro B x y
  exact ⟨fun h hS => (r.letters l a b S).equiv.injective (funext fun i => h i hS),
    fun h i hS => congrArg (fun z => (r.letters l a b S).equiv z i) (h hS)⟩

theorem letters_charge (h : ℝ) :
    charge (r.letters l a b S) (fun _ => h) = S.mass * h *
      (Module.finrank ℚ K * (n * (portion l * amount v T n (denom J Z*d)
        (denom J Z*a) (denom J Z*b)))) := by
  let D := extent l T n d a b
  let _ := r.ctx.finite r.hn D
  let _ := Finite.of_equiv _ (r.places l a b).symm
  let _ : Nonempty (Symbols (d:=d) l v T n a b) :=
    ⟨(r.places l a b).symm 0⟩
  rw [charge_same _ S h (fun _ => rfl),Nat.card_congr (r.places l a b),
    r.ctx.capacity r.hn D]
  exact congrArg (S.mass * h * ·) (r.valid_signal l a b).2

def tilt : Tilt (r.letters l a b S) where
  slope u := -(u.2.val:ℝ) / extent l T n d a b u.1
  bounded u := by
    have hm : (u.2.val:ℝ) < extent l T n d a b u.1 := by exact_mod_cast u.2.isLt
    have hp := lt_of_le_of_lt (Nat.cast_nonneg _) hm
    exact ⟨(le_div_iff₀ hp).mpr (by linarith),
      div_nonpos_of_nonpos_of_nonneg (by simp) hp.le⟩

theorem tilt_value (i : Places T) (j : Fin (extent l T n d a b i))
    (g : Gradient) (k : ℕ)
    (h : g.step*2^k*(extent l T n d a b i) = g.span) :
    g.span*(r.tilt l a b S).slope ⟨i,j⟩ = -(g.step*2^k*j.val) := by
  change g.span*(-(j.val:ℝ) / extent l T n d a b i) = _
  have hp : (extent l T n d a b i : ℝ) ≠ 0 := by exact_mod_cast ((Nat.zero_le _).trans_lt j.isLt).ne'
  rw [← h]
  field_simp

end Pool.Kit

end
end Erdos137.Scalar.Frame.Cold.Prior.Carry
namespace Erdos137.Scalar.Frame.Cold.Prior.Carry
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Shadow
open Real (log)
open scoped Classical BigOperators
noncomputable section
variable {K X Y Z : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
  {L : ScaledModel v κ} [Finite X] [Nonempty X] {A : Env X} {P : Shadow.Stage K A} 
  [Finite Z] [Nonempty Z] {B : Env Z} {Q : Shadow.Stage K B} {e : X ≃ Z}
  {s b c : ℝ}



open Profile
variable [Profiles] [Bose] [Degree.SegreTheory] {B₀ : WindowPrice.System K}
  {T : Test K P.env} {M ε : ℝ}

omit [Profiles] [Bose] [Degree.SegreTheory] in
theorem via_plans (h : ∀ L : ScaledModel B₀.v₀ 0, ∃ (R : Shadow.Stage K P.env)
    (Z : Type) (_ : Finite Z) (_ : Nonempty Z) (B : Env Z) (Q : Shadow.Stage K B)
    (e : X ≃ Z) (t : Twin (P.join R) Q L e) (m : Twin.Mounted t s)
    (I : Type) (_ : Fintype I) (c : I → Column t.q.work.Y)
    (a : Rows X) (ha : a.env = A) (D : Tilt a) (F : Forest L Q.env)
    (u H x y : ℝ),
    Nonempty (m.Plan ha D c (extendRead R (T.read L)) F u H) ∧
    M - x ≤ F.low - Q.base ∧ charge a (fun _ => H) ≤ M + y ∧
    4*x + 3*y + 6*P.err + 7*R.err + 7*Q.err ≤ ε) :
    GoodOpening B₀ P T s M ε := by
  intro L
  obtain ⟨R,Z,_,_,B,Q,e,t,m,I,_,c,a,ha,D,F,u,H,x,y,⟨p⟩,hf,hm,hb⟩ := h L
  exact ⟨R,Z,_,_,B,Q,e,t,m,I,_,c,a,ha,D.slope,F,u,H,x,y,p.endpoints,hf,hm,
    fun i => (D.balance s H u i).le,hb⟩

end
end Erdos137.Scalar.Frame.Cold.Prior.Carry
