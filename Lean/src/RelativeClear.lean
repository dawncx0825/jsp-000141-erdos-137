import RelativeContact

noncomputable section
set_option autoImplicit false
namespace Erdos364.Relative
open NumberField Module Finset OAI.NumberTheory.Beal.Jets

variable {p : Nat.Primes} {F E : Type} [Field F] [Field E] [NumberField F] [NumberField E]
  {P : Prism p F} {Q : Prism p E} {i : F →+* E} {φ ψ : F →+* ℂ_[p]} {m : ℕ}

def absolute (Q : Prism p E) : Jet ℂ_[p] ℂ_[p] where
  f := RingHom.id _
  iso _ := rfl
  D := Q.D
  add := Q.D_add
  mul := Q.D_mul

/-- The new first-order correction differs by a multiple of the square
of the branch parameter. It is enough to evaluate its coefficient once. -/
theorem clear {σ : E →+* ℂ_[p]} {a b : Q.R} {c : ℂ_[p]}
    (hξ : Q.xi m = a*b) (ha : Q.ev (m,σ) a = 0) (hb : Q.ev (m,σ) b = c)
    (u v : 𝓞 E) (x z : ℂ_[p]) (hx : ‖x‖ ≤ 1) (hz : ‖z‖ ≤ 1)
    (hd : ‖z * Q.D x‖ ≤ 1) (he : σ v = σ u * x) :
    Q.eta (m,σ)^2 ∣ Q.teich m z * Q.of v -
      Q.of u * (Q.teich m z * Q.teich m x + a * Q.teich m (z * (c * Q.D x))) := by
  have hc := Q.norm_ev_le_one (m,σ) b
  rw [hb] at hc
  have hrel : ‖z * (c * Q.D x)‖ ≤ 1 := by
    rw [mul_left_comm]
    exact Jet.mul_bound hc hd
  have hker : Q.eta (m,σ) ∣ b * Q.teich m (z * Q.D x) - Q.teich m (z * (c * Q.D x)) := by
    rw [← Q.ker,map_sub,map_mul,hb,Q.ev_teich _ _ _ hd,Q.ev_teich _ _ _ hrel,
      mul_left_comm,sub_self]
  have h := Q.clear (m,σ) u v x z hx hz hd he
  rw [hξ,sq] at h
  rw [sq]
  convert dvd_add h (dvd_mul_of_dvd_right
    (mul_dvd_mul ((Q.ker _ _).mp ha) hker) (Q.of u)) using 1
  ring

namespace Along

variable (A : Along i P Q)

def factor (m : ℕ) (φ : F →+* ℂ_[p]) : Q.R := A.map (P.eta (m,φ))

theorem split (m : ℕ) (hne : φ ≠ ψ) (hpair : ∀ σ, σ = φ ∨ σ = ψ) :
    Q.xi m = A.factor m φ * A.factor m ψ := by
  classical
  have heq : (univ : Finset (F →+* ℂ_[p])) = {φ,ψ} := by ext σ; simp [hpair σ]
  rw [← A.xi, P.xi_eq_prod,heq,prod_pair hne,map_mul]
  rfl

theorem zero (m : ℕ) {σ : E →+* ℂ_[p]} (hσ : σ.comp i = φ) :
    Q.ev (m,σ) (A.factor m φ) = 0 := by
  rw [factor,A.ev,hσ]
  exact (P.ker ..).mpr dvd_rfl

theorem other (m : ℕ) {σ : E →+* ℂ_[p]} (hσ : σ.comp i = φ) (ψ : F →+* ℂ_[p]) :
    Q.ev (m,σ) (A.factor m ψ) = P.ev (m,φ) (P.eta (m,ψ)) := by
  rw [factor,A.ev,hσ]

/-- A single jet works at every embedding in one fiber and gives the
required integral correction at every arithmetic slope in that fiber. -/
theorem relative_jet {r : 𝓞 F} (hr : r^2 = 3) (hF : finrank ℚ F = 2)
    (m : ℕ) (φ : F →+* ℂ_[p]) :
    ∃ (b : Q.R) (c : ℂ_[p]) (J : Jet ℂ_[p] ℂ_[p]),
      Q.xi m = A.factor m φ * b ∧ ‖c‖ = ‖2*φ r‖ ∧ J.f = RingHom.id _ ∧
      (∀ x, J.D x = c * Q.D x) ∧ J.Good (φ r) ∧
      ∀ σ : E →+* ℂ_[p], σ.comp i = φ →
        Q.ev (m,σ) b = c ∧
        ∀ (u v : 𝓞 E) (x z : ℂ_[p]), ‖x‖ ≤ 1 → ‖z‖ ≤ 1 →
          ‖z * Q.D x‖ ≤ 1 → σ v = σ u * x →
          Q.eta (m,σ)^2 ∣ Q.teich m z * Q.of v -
            Q.of u * (Q.teich m z * Q.teich m x + A.factor m φ * Q.teich m (z * J.D x)) := by
  obtain ⟨ψ,hne,hpair⟩ := partner hF φ
  have hx := A.split m hne hpair
  have he := contact P m hr hF hne hpair
  let c := P.ev (m,φ) (P.eta (m,ψ))
  let J := (absolute Q).relative c (P.norm_ev_le_one _ _)
  refine ⟨A.factor m ψ,c,J,hx,he,rfl,fun _ => rfl,
    (absolute Q).relative_good_root (root_map hr φ) he.le,?_⟩
  intro σ hσ
  exact ⟨A.other m hσ ψ,clear hx (A.zero m hσ) (A.other m hσ ψ)⟩

end Along
end Erdos364.Relative
