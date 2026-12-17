import GeomRepaint

/- The extra prelude absorbs the common exponential factor. The
   remaining radii are independent of the reserve and of the zoom. -/
noncomputable section
namespace Erdos137.Relative.Multiplex.Gather
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Gauss Cone Sensor WindowPrice WindowPrice.Mux Finset Clock Hermite Real NumberField Filter
open scoped Classical
variable {E X D : Type} [Field E] [NumberField E] {A : Env X}
  (G : Joint.Plan E A) [Fintype D] [DecidableEq D] (P : Mux E A Unit D 1)
  (g : Factor) {n b : ℕ} (m : Mark G)
  {κ C M T u ε : ℝ} (hk : 0 < κ) {U : Joint.Common E}
  [Fintype X] (v : InfinitePlace E)

def panel (n : ℕ) (a : Act G m D n) :=
  exp (Clock.low (G.mux P) g ((Calibrated.ledger G P hk g n).low v) a.1.val a.2 +
    Clock.high ((Calibrated.ledger G P hk g n).high v) 0 a.1.val a.2)

omit [Fintype X] in
theorem log_area (C : ℝ) (d : Fin (n+2) → ℝ) (j : Fin (n+2)) :
    Prelude.radii C (fun i => ∑ k ∈ Iic i, d k) j.succ =
      d j - if j = 0 then C else 0 := by
  cases j using Fin.cases with
  | zero =>
    have e : Iic (0 : Fin (n+2)) = {0} := by ext; simp
    simp only [Prelude.radii,increment,prepend,Fin.cases_succ,Fin.castSucc_zero,Fin.cases_zero,e,sum_singleton,ite_true]
  | succ j =>
    have e : Iic j.succ = insert j.succ (Iic j.castSucc) := by
      ext k; simp only [mem_Iic,mem_insert,Fin.le_def,Fin.val_succ,Fin.val_castSucc,Fin.ext_iff]
      omega
    have he : j.succ ∉ Iic j.castSucc := by simp
    simp only [Prelude.radii,increment,prepend,Fin.cases_succ,
      show j.succ.castSucc = j.castSucc.succ by rfl,Fin.succ_ne_zero,ite_false,e,sum_insert he]
    simp

theorem panel_eq (C : ℝ) (a : Act G m D n) :
    exp (adjust G P g C (rad G P g hk C v n) a.1.val (cursor G P g m a.1 a.2.succ)) =
    panel G P g m hk v n a := by
  rcases a with ⟨⟨⟨i,x⟩,k,h⟩,j⟩
  change pin G D m k = i at h
  subst i
  change exp (Prelude.radii C (fun i => ∑ l ∈ Iic i,
    rad G P g hk C v n ⟨pin G D m k,x⟩ l) j.succ) = _
  rw [log_area]
  unfold panel rad Ledger.radii Clock.radius
  cases j using Fin.cases <;> simp [Clock.high]

def point (z : (routing G P g n).Vars b → ℂ) :=
  z ∘ Option.map (port G P g m n b)

theorem panel_norm (z : (routing G P g n).Vars b → ℂ)
    (hz : OnTorus G P g C z κ M (rad G P g hk C v n)) (a : Act G m D n) :
    ‖point G P g m z (some a)‖ = panel G P g m hk v n a := by
  unfold point
  rw [Function.comp_apply,hz]
  exact panel_eq G P g m hk v C a

theorem warp_norm (z : (routing G P g n).Vars b → ℂ)
    (hz : OnTorus G P g C z κ M (rad G P g hk C v n)) :
    ‖point G P g m z none‖ = exp (-M/κ) := hz none

theorem top_norm (z : (routing G P g n).Vars b → ℂ)
    (hz : OnTorus G P g C z κ M (rad G P g hk C v n)) (p : Selected (pin G D m) n) :
    ‖(exp (-C):ℂ) * z ((routing G P g n).coord b p.val (cursor G P g m p 0))‖ = 1 := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _),hz]
  rcases p with ⟨⟨i,x⟩,k,h⟩
  change pin G D m k = i at h
  subst i
  change exp (-C) * exp (Prelude.radii C (fun j => ∑ l ∈ Iic j,
    rad G P g hk C v n ⟨pin G D m k,x⟩ l) 0) = 1
  simp [Prelude.radii,increment,prepend,← exp_add]

section
variable {G P g m v hk} (d : Dial G P g hk U C n M T u ε v m)
    {F : Recipe.Blank (pin G D m) (G.mux P) g n} {δ : ℝ}
    (B : ∀ q, Recipe.Painted (F q) v.embedding (panel G P g m hk v n) δ)
    (R : Type) [Field R] [NumberField R] [IsTotallyReal R] [Algebra R E] [IsGalois R E]

def full : FullDevice d where
  B := Recipe.device B (conjugator R v.embedding)
  safe := Recipe.device_safe B _
  valid := Recipe.reusable B _ U.P.v₀ d.order
  Y := Recipe.echo B
  echo_safe := Recipe.echo_safe B
  echo_valid := Recipe.echo_reusable B U.P.v₀ d.order

end
end Erdos137.Relative.Multiplex.Gather
#print axioms Erdos137.Relative.Multiplex.Gather.panel_norm
#print axioms Erdos137.Relative.Multiplex.Gather.top_norm
#print axioms Erdos137.Relative.Multiplex.Gather.full
