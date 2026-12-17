import UpTensorCalibratedLevel
import UpTensorLaneExtension
import UpTensorBounds

namespace Erdos137.Calibration.Edge
open NumberField Finset
open scoped Classical BigOperators
noncomputable section

variable {K σ : Type} [Field K] [NumberField K] {G n : ℕ}

abbrev History (G : ℕ) (σ : Type) := Fin G → Option σ
abbrev Factor (K : Type) [Field K] (n : ℕ) := Matrix (Fin n) (Fin n) (𝓞 K)

structure State (K σ : Type) [Field K] (G n : ℕ) where
  history : History G σ
  mat : Fin G → Factor K n
  step : Fin G → Fin n → ℝ

structure Legal (B H : ℝ) (M : Factor K n) (h : Fin n → ℝ) : Prop where
  unit : IsUnit M
  small : ∀ i (τ : K →ₐ[ℚ] ℂ) j, ‖τ (M i j:K)‖ ≤ B
  box : h ∈ orderedBox n H

variable {B H : ℝ}

theorem legal_one (hB : 1 ≤ B) (hH : 0 ≤ H) :
    Legal B H (1 : Factor K n) 0 := by
  refine ⟨isUnit_one,?_,fun _ _ _ => le_rfl,fun _ => ⟨le_rfl,hH⟩⟩
  intro i τ j
  by_cases h : i = j
  · subst j
    simpa using hB
  simpa [Matrix.one_apply,h] using (zero_le_one.trans hB)

namespace State
omit [NumberField K]
variable (x : State K σ G n) (p : Fin G) (s : σ) (M : Factor K n) (h : Fin n → ℝ)

/-- Only the instruction list changes in the basal comparison. -/
def basal : State K σ G n :=
  {x with history := Function.update x.history p (some s)}

/-- The changed factor and its basal comparison refer to the same new packets. -/
def install : State K σ G n :=
  {x.basal p s with mat := Function.update x.mat p M, step := Function.update x.step p h}

theorem mat_eq : (x.install p s M h).mat p = M := Function.update_self ..
theorem step_eq : (x.install p s M h).step p = h := Function.update_self ..

theorem mat_ne (q : Fin G) (hq : q ≠ p) :
    (x.install p s M h).mat q = x.mat q := Function.update_of_ne hq ..

theorem step_ne (q : Fin G) (hq : q ≠ p) :
    (x.install p s M h).step q = x.step q := Function.update_of_ne hq ..

end State

def start (K σ : Type) [Field K] (G n : ℕ) : State K σ G n :=
  ⟨fun _ => none,fun _ => 1,fun _ => 0⟩

structure Valid (B H : ℝ) (i : ℕ) (x : State K σ G n) : Prop where
  used : ∀ p, x.history p = none ↔ i ≤ p.val
  fresh : ∀ p, i ≤ p.val → x.mat p = 1 ∧ x.step p = 0
  test : ∀ p, Legal B H (x.mat p) (x.step p)

theorem valid_start (hB : 1 ≤ B) (hH : 0 ≤ H) :
    Valid B H 0 (start K σ G n) :=
  ⟨fun _ => iff_of_true rfl (Nat.zero_le _),fun _ _ => ⟨rfl,rfl⟩,
   fun _ => legal_one hB hH⟩

variable {i : ℕ} {x : State K σ G n} {p : Fin G} {s : σ} {M : Factor K n} {h : Fin n → ℝ}

theorem Valid.install (hx : Valid B H i x) (hp : p.val = i)
    (hs : Legal B H M h) : Valid B H (i+1) (x.install p s M h) := by
  refine ⟨?_,?_,?_⟩
  · intro q
    change Function.update x.history p (some s) q = none ↔ _
    by_cases he : q = p
    · subst q
      simp [hp]
    have hne : q.val ≠ p.val := fun he' => he (Fin.ext he')
    rw [Function.update_of_ne he,hx.used]
    omega
  · intro q hq
    have he : q ≠ p := by intro he; subst q; omega
    rw [x.mat_ne p s M h q he,x.step_ne p s M h q he]
    exact hx.fresh q (by omega)
  intro q
  by_cases he : q = p
  · subst q
    rw [State.mat_eq,State.step_eq]
    exact hs
  rw [x.mat_ne p s M h q he,x.step_ne p s M h q he]
  exact hx.test q

theorem Valid.basal (hx : Valid B H i x) (hp : p.val = i) :
    Valid B H (i+1) (x.basal p s) := by
  have hv := hx.install (s:=s) hp (hx.test p)
  have he : x.install p s (x.mat p) (x.step p) = x.basal p s := by
    simp [State.install,State.basal]
  exact he ▸ hv

/-- Any candidate and every bounded unimodular factor, fixed across prefixes. -/
def child (B H : ℝ) (i : ℕ) (x y z : State K σ G n) : Prop :=
  ∃ p : Fin G, p.val = i ∧ ∃ (s : σ) (M : Factor K n) (h : Fin n → ℝ),
    Legal B H M h ∧ y = x.basal p s ∧ z = x.install p s M h

theorem child_intro (hp : p.val = i) (hs : Legal B H M h) :
    child B H i x (x.basal p s) (x.install p s M h) :=
  ⟨p,hp,s,M,h,hs,rfl,rfl⟩

theorem child_valid {y z : State K σ G n} (hx : Valid B H i x) (e : child B H i x y z) :
    Valid B H (i+1) y ∧ Valid B H (i+1) z ∧
    y.history = z.history ∧ y.mat = x.mat ∧ y.step = x.step := by
  obtain ⟨p,hp,s,M,h,hs,rfl,rfl⟩ := e
  exact ⟨hx.basal hp,hx.install hp hs,rfl,rfl,rfl⟩

theorem Valid.depth_insert [NeZero n] (hx : Valid B H i x) (hp : p.val = i) (D : ℝ) :
    depth D (x.install p s M h).step = fun w => depth D x.step w + h (w p) :=
  inserted_depth D p x.step (x.install p s M h).step h
    (fun j => congrFun (hx.fresh p hp.ge).2 j) (x.step_eq p s M h) (x.step_ne p s M h)

end
end Erdos137.Calibration.Edge
#print axioms Erdos137.Calibration.Edge.child_valid
#print axioms Erdos137.Calibration.Edge.Valid.depth_insert
