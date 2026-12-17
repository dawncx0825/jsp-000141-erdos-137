/-
Adapted from OpenAI math d8a83e95,
OAI/NumberTheory/Beal/JetBounds/Clear.lean, Apache License 2.0.
Clearing along one fiber uses the relative generator and the rescaled jet.
-/
import RelativeFiber
import OAI.NumberTheory.Beal.JetBounds.Clear

noncomputable section
set_option autoImplicit false
namespace Erdos364.Relative
open NumberField Real OAI.NumberTheory.Beal.Jets

variable {p : Nat.Primes} {E F : Type} [Field E] [Field F] [NumberField E] [NumberField F]
  {P : Prism p F} {Q : Prism p E} {i : F →+* E}

structure Cleared (Q : Prism p E) (m : ℕ) (a : Q.R) (δ c d : ℝ)
    (S : Finset (E →+* ℂ_[p])) (hot cold : S → 𝓞 E) where
  Z : ℝ
  nonneg : 0 ≤ Z
  shift : 0 ≤ Z + d
  pivot : Q.R
  pivot_ne (σ : E →+* ℂ_[p]) : Q.ev (m,σ) pivot ≠ 0
  pivot_w (σ : E →+* ℂ_[p]) : Q.w (m,σ) pivot = (Z + δ) / factor p m
  z : Q.R
  teich : Q.isTeich z
  ne : z ≠ 0
  w (slot : Slot p E) : Q.w slot z = Z / factor p m
  t₀ : Q.R
  t₁ : Q.R
  value : Q.AtLeast t₀ ((Z + c) / factor p m)
  deriv : Q.AtLeast t₁ ((Z + d) / factor p m)
  alpha (σ : S) : Q.eta (m,σ.val) ^ 2 ∣ z^2 * Q.of (hot σ) - pivot*z
  beta (σ : S) : Q.eta (m,σ.val) ^ 2 ∣ z^2 * Q.of (cold σ) - pivot*(t₀ + a*t₁)

private theorem atLeast {t : Q.R} (ht : Q.isTeich t)
    (m : ℕ) (σ : E →+* ℂ_[p]) {c : ℝ} (h : ‖Q.ev (m,σ) t‖ ≤ exp (-c)) :
    Q.AtLeast t (c / factor p m) := by
  refine ⟨ht, fun hn i => ?_⟩
  rw [Q.teich_w ht i (m,σ)]
  have he := log_le_log (norm_pos_iff.mpr (Q.teich_ne ht hn _)) h
  rw [log_exp, ← neg_le_neg_iff, neg_neg] at he
  exact div_le_div_of_nonneg_right he (factor_pos ..).le

private lemma small_factor (d : ℝ) (u v : ℂ_[p]) :
    ∃ y : ℂ_[p], 0 < ‖y‖ ∧ ‖y‖ ≤ 1 ∧ ‖y‖ ≤ exp d ∧ ‖y*u‖ ≤ 1 ∧ ‖y*v‖ ≤ 1 := by
  have hr : 0 < 1 + ‖u‖ + ‖v‖ := by positivity
  obtain ⟨y,hp,hy⟩ := NormedField.exists_norm_lt ℂ_[p]
    (lt_min (exp_pos d) (one_div_pos.mpr hr))
  obtain ⟨he,hm⟩ := le_min_iff.mp hy.le
  have h := (le_div_iff₀ hr).mp hm
  refine ⟨y,hp,?_,he,?_,?_⟩
  · exact hm.trans (div_le_self zero_le_one (by simp [add_assoc]; positivity))
  · rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg v]) hp.le).trans h
  · rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg u]) hp.le).trans h

/-- The arithmetic inputs are the common pivot and slope at the embeddings
of one fiber. The slope estimate is uniform for jets integral on the root. -/
theorem Along.clearing (A : Along i P Q) {r : 𝓞 F} (hr : r^2 = 3)
    (hF : Module.finrank ℚ F = 2) (m : ℕ) (φ : F →+* ℂ_[p])
    (hot cold : fiber i φ → 𝓞 E) {c d δ : ℝ} {u x : ℂ_[p]}
    (nu : u ≠ 0) (hu : ‖u‖ ≤ 1) (wu : -log ‖u‖ = δ)
    (hx : ‖x‖ ≤ exp (-c)) (hc : 0 ≤ c)
    (hd : ∀ J : Jet ℂ_[p] ℂ_[p], J.Good (φ r) → ‖J.D x‖ ≤ exp (-d))
    (eu : ∀ σ : fiber i φ, σ.val (hot σ) = u)
    (ex : ∀ σ : fiber i φ, σ.val (cold σ) = u*x) :
    Nonempty (Cleared Q m (A.factor m φ) δ c d (fiber i φ) hot cold) := by
  obtain ⟨_,_,J,_,_,_,_,hg,hclear⟩ := A.relative_jet hr hF m φ
  have hdx := hd J hg
  have hx' : ‖x‖ ≤ 1 := hx.trans (exp_le_one_iff.mpr (neg_nonpos.mpr hc))
  obtain ⟨y,hp,hy,hys,hyu,hyx⟩ := small_factor d (Q.D u) (Q.D x)
  let Z := -log ‖y‖
  have ey : ‖y‖ = exp (-Z) := by rw [show -Z = log ‖y‖ from neg_neg _,exp_log hp]
  rw [ey,exp_le_exp] at hys
  have shift : 0 ≤ Z+d := by linarith only [hys]
  have sm {v : ℂ_[p]} {l : ℝ} (hv : ‖v‖ ≤ exp (-l)) :
      ‖y*v‖ ≤ exp (-(Z+l)) := by
    rw [norm_mul,neg_add,exp_add,← ey]
    exact mul_le_mul_of_nonneg_left hv hp.le
  have hj : ‖y * J.D x‖ ≤ 1 :=
    (sm hdx).trans (exp_le_one_iff.mpr (neg_nonpos.mpr shift))
  let z := Q.teich m y
  have ez σ : Q.ev (m,σ) z = y := Q.ev_teich _ _ _ hy
  let a := z * Q.teich m u + Q.xi m * Q.teich m (y * Q.D u)
  have ea σ : Q.ev (m,σ) a = y*u := by
    have e : Q.ev (m,σ) (Q.xi m) = 0 := (Q.ker ..).mpr (Q.eta_dvd_xi _)
    unfold a
    rw [map_add,map_mul,map_mul,ez,Q.ev_teich _ _ _ hu,e,zero_mul,add_zero]
  have dv (σ : fiber i φ) : Q.eta (m,σ.val)^2 ∣ z * Q.of (hot σ) - a := by
    have he : σ.val (hot σ) = σ.val (1 : 𝓞 E) * u := by simp [eu]
    have := Q.clear (m,σ.val) 1 _ u y hu hy hyu he
    rw [map_one,one_mul] at this
    exact this
  let t₀ := z * Q.teich m x
  let t₁ := Q.teich m (y * J.D x)
  let σ₀ : E →+* ℂ_[p] := Classical.ofNonempty
  have ny := norm_pos_iff.mp hp
  have tz := Q.isTeich_teich m y
  refine ⟨⟨Z,neg_nonneg.mpr (log_nonpos hp.le hy),shift,a,
    fun ρ => by rw [ea]; exact mul_ne_zero ny nu,?_,z,tz,?_,?_,t₀,t₁,?_,?_,?_,?_⟩⟩
  · intro ρ
    rw [Prism.w,ea,norm_mul,log_mul hp.ne' (norm_ne_zero_iff.mpr nu),neg_add,wu]
    rfl
  · intro h0; exact ny (by rw [← ez σ₀,h0,map_zero])
  · intro j
    rw [Q.teich_w tz j (m,σ₀),Prism.w,ez]
    rfl
  · refine atLeast (Q.teich_mul tz (Q.isTeich_teich ..)) m σ₀ ?_
    rw [map_mul,ez,Q.ev_teich _ _ _ hx']
    exact sm hx
  · refine atLeast (Q.isTeich_teich ..) m σ₀ ?_
    rw [Q.ev_teich _ _ _ hj]
    exact sm hdx
  · intro σ
    rw [sq z,mul_assoc,mul_comm a,← mul_sub]
    exact dvd_mul_of_dvd_right (dv σ) _
  · intro σ
    let t := t₀ + A.factor m φ * t₁
    have h : Q.eta (m,σ.val)^2 ∣ z * Q.of (cold σ) - Q.of (hot σ) * t :=
      (hclear σ (mem_fiber.mp σ.property)).2 _ _ x y hx' hy hyx
        ((ex σ).trans (by rw [eu]))
    have := dvd_add (dvd_mul_of_dvd_right h z) (dvd_mul_of_dvd_left (dv σ) t)
    rw [mul_sub,sub_mul,mul_assoc z (Q.of (hot σ)),sub_add_sub_cancel,← mul_assoc,← sq] at this
    exact this

end Erdos364.Relative
