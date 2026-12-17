import GeomSpecialize

/-! The two-state Newton cut at a single archimedean embedding.
All coefficients with X-exponent d are taken from the actual
deformed tensor power. The cold and archimedean claims hold for
the same correction. -/
namespace Erdos137.Relative.Newton
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open Gauss Cone Finset NumberField Real
open scoped Classical BigOperators
noncomputable section

variable {ν A B K X : Type} [Field A] [Field B] [Field K] [Finite ν] [Fintype X]

theorem cut_poly {a : Arena A B} {p : PriceAt B} (hp : Good a p)
    (L : Layout Plane X) {s : Finset Plane} (hs : s.Nonempty) (hL : L.supp ⊆ s)
    (T : X → MvPolynomial ν A) (P : X → MvPolynomial (Option ν) A)
    (ht : ∀ x, specialize (P x) = T x)
    {w w₂ : ν → ℝ} {w₁ : Option ν → ℝ} {ε δ t q : ℝ}
    (hε : 2*ε < δ) (htp : 0 < t) (hq : 0 ≤ q)
    {n : ℕ} {d : ν →₀ ℕ} (he : PowerCoeff L T ε n d)
    (hc : n * poly a p L T w ≤
      p.price.real (L.pow n) (a.emb ∘ coeff (tpow T n) d) - wt d w + n * ε)
    {D : Finset (Option ν →₀ ℕ)} (hd : ∀ x, (tpow P n x).support ⊆ D)
    {i : K →+* A} {M : (K →+* ℂ) → ℝ} {r : (K →+* ℂ) → Option ν → ℝ}
    (ha : PolyArch i P r M) (η : K →+* ℂ)
    (hr : t • r η = w₁ - fill w + q • fill (w₂ - w)) :
    ∃ U : (Fin n → X) → A,
      (∃ J : Finset (Option ν →₀ ℕ), J ⊆ D ∧ U = ∑ e ∈ J, coeff (tpow P n) e) ∧
      (U ≠ 0 → p.price.real (L.pow n) (a.emb ∘ U) ≤
        wt d w + n*(poly a p L T w - δ) + 2*(Flat.width s * log D.card)) ∧
      ∀ σ : A →+* ℂ, σ.comp i = η → (∑ x, ‖σ ((coeff (tpow T n) d - U) x)‖) ≤
        D.card * exp ((n/t)*(t*M η+(poly a p L P w₁-poly a p L T w)+
          q*(poly a p L T w₂-poly a p L T w)+(1+q)*δ)) := by
  let F := D.filter (fun e => shadow e = d)
  let Q (e : F) := coeff (tpow P n) e.val
  let u (e : F) := wt e.val w₁ - wt d w
  let v := wt d w₂ - wt d w
  let C := poly a p L T w
  let C₁ := poly a p L P w₁
  let C₂ := poly a p L T w₂
  let b := n*(C-δ)-n*C₁
  have hF : coeff (tpow T n) d = ∑ e, Q e := coeff_fiber P ht n d hd
  have hcard : Fintype.card F ≤ D.card := by
    rw [Fintype.card_coe]
    exact card_filter_le _ _
  have hne : Nonempty F := by
    by_contra! h
    exact he.ne (by rw [hF]; simp)
  have hPn : P ≠ 0 := by
    intro h
    have ht' : T = 0 := funext fun x => by rw [← ht,h]; exact map_zero _
    have hh : tpow T n = 0 := by
      let : NeZero n := ⟨he.pos.ne'⟩
      funext x
      simp [ht',tpow,tpi,he.pos.ne']
    exact he.ne (by rw [hh,coeff_zero])
  have hs' := (L.supp_pow n).trans hL
  have hv : n*(C-δ) ≤ n*C₂+v := by
    have h₂ := he.le hp w₂
    exact (second_state (a:=wt d w)
      (z:=p.price.real (L.pow n) (a.emb ∘ coeff (tpow T n) d))
      (Nat.cast_pos.mpr he.pos) hε (by unfold C; linarith)
      (by unfold C₂ v; linarith)).le
  refine ⟨discard Q u b, ?_, ?_, ?_⟩
  · let J := F.filter (fun e => wt e w₁ - wt d w ≤ b)
    refine ⟨J, (filter_subset _ F).trans (filter_subset _ D), ?_⟩
    unfold J
    rw [sum_filter,← sum_attach]
    rfl
  · intro hn
    let c := n*C₁ + wt d w + Flat.width s * log D.card
    have hQ (e : F) (h : Q e ≠ 0) :
        p.price.real (L.pow n) (a.emb ∘ Q e) ≤ c + u e := by
      have h' := hp.lower w₁ hs hs' hd h
      have hpow : a.eval w₁ ∘ tpow P n = tpow (a.eval w₁ ∘ P) n := by
        funext x; simp [tpow,tpi]
      rw [hpow,real_tpow _ _ (eval_ne (hp.inj w₁) hPn)] at h'
      unfold c C₁ poly u Q
      unfold Q at h
      linarith only [h']
    have hlog := mul_le_mul_of_nonneg_left
      (log_le_log (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr hne))
        (Nat.cast_le.mpr hcard)) (p.price.width_nonneg _ hs)
    refine (cold_discard p a.emb _ hs hs' Q u b c hQ hn).trans ?_
    unfold c b C
    linarith only [hlog]
  · intro σ hσ
    subst η
    rw [hF]
    refine (remainder σ Q u hq htp hv ?_).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (exp_pos _).le)
    intro e
    have h' := ((ha.pow n).cauchy e.val) σ
    dsimp only at h'
    rw [radius_identity e.val d (mem_filter.mp e.property).2 w w₂ w₁ _ q t htp hr] at h'
    exact h'

end
end Erdos137.Relative.Newton
#print axioms Erdos137.Relative.Newton.cut_poly
