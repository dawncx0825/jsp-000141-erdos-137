/-
Adapted from OpenAI math d8a83e95 JetBounds/Cover.lean,
Apache 2.0. Each conjugate has a different family of bands, indexed
by multiples of the absolute degree at a common auxiliary prime.
-/
import NeutralPeriods
import OAI.NumberTheory.Beal.JetBounds.Cover
import OAI.NumberTheory.Beal.Jets.Lower
import OAI.NumberTheory.Beal.Jets.PrismConstruction

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

namespace Erdos364.Relative.Neutral
open NumberField OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter Jets Profile
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
variable {x : W.Val (fun _ => 𝓞 K)} {I : Sector} {c : Cut}
variable [IsGalois ℚ K] [Profiles]

private lemma iteration (base : Lower K) (hk : 0 < κ) (hu : v.abv (discr K) = 1)
    {f : ℝ → ℝ} (hf : Window 0 f)
    (low : ∀ r, 0 < r → r * f r ≤ κ * Real.log v.resPrime.val)
    (n : ℕ) (hx : L.RealizesProfile W c f ((frob v)^n • x)) :
    L.RealizesProfile W c (fun r => f ((v.resPrime.val:ℝ)^n * r)) x := by
  induction n generalizing x with
  | zero => simpa using hx
  | succ n ih =>
    simp_rw [pow_succ, mul_assoc]
    have h := prime_gt v.resPrime
    have hp := pow_pos (one_pos.trans h) n
    apply (realizesProfile_frob_iff base hk hu (hf.dilate hp) ?_).mpr
    · rw [pow_succ,mul_smul] at hx
      exact ih hx
    · intro r hr
      refine le_trans ?_ (low _ (mul_pos hp hr))
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hr.le (one_le_pow₀ h.le))
        (hf.le (mul_pos hp hr))

theorem orbit_covers (hk : 0 < κ) (hu : v.abv (discr K) = 1)
    {ι : Type} [Fintype ι] {D : Gal(K/ℚ) → ι → Band} {t : ℝ} (ht : 0 ≤ t)
    (cover : ∀ σ, OrbitCover (Fintype.card Gal(K/ℚ)) v.resPrime (D σ))
    (low : ∀ σ i, t * (D σ i).hi ≤ κ * Real.log v.resPrime.val)
    (hx : ∀ (σ : Gal(K/ℚ)) i, L.RealizesProfile W (.full I) ((D σ i).up 0 t) (σ • x)) :
    W.At (up t) (fun i w => modO v.resPrime.val (x i w)) := by
  let e := Fintype.card Gal(K/ℚ)
  have he : 0 < e := Fintype.card_pos
  have base : Lower K := Jets.lower K (Jets.prisms K)
  have : Nonempty ι := (cover 1 1 one_pos).nonempty
  obtain ⟨a, _, ha⟩ := Finset.univ.exists_min_image
    (fun i : Gal(K/ℚ) × ι => (D i.1 i.2).lo) Finset.univ_nonempty
  have hp := prime_gt v.resPrime
  have pp := one_pos.trans hp
  let R := Strip.period v.resPrime _ (div_pos (D a.1 a.2).pos pp)
  have hi : R.hi = (D a.1 a.2).lo := mul_div_cancel₀ _ pp.ne'
  refine period_at base hk hu (D := R) (I := I) rfl ht ?_ ?_
  · rw [hi]
    exact (mul_le_mul_of_nonneg_left (D a.1 a.2).lt.le ht).trans (low _ _)
  intro σ
  obtain ⟨z, _, hz⟩ := Finset.univ.exists_max_image (fun i => (D σ i).hi) Finset.univ_nonempty
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt ((D σ z).hi / R.lo) hp
  rw [div_lt_iff₀ R.pos] at hN
  let f (j : ι × Fin (N+1)) (r : ℝ) :=
    (D σ j.1).up 0 t ((v.resPrime.val:ℝ)^(e * j.2.val) * r)
  have hf j : Window 0 (f j) :=
    ((D σ j.1).window_up ..).dilate (pow_pos pp _)
  refine ScaledModel.RealizesProfile.of_cover (f := f) (s := Finset.univ) ?_
    (fun j _ => (hf j).toRadial) (R.window_up ..).toRadial ?_
  · rintro ⟨i,n⟩ _
    refine iteration base hk hu ((D σ i).window_up ..) ?_ (e*n.val) ?_
    · intro r hr
      by_cases hd : r ∈ D σ i
      · rw [(D σ i).up_of_mem _ _ hd, max_eq_right ht, mul_comm]
        exact (mul_le_mul_of_nonneg_left hd.2.le ht).trans (low σ i)
      · rw [(D σ i).up_of_notMem _ _ hd, mul_zero]
        exact mul_nonneg hk.le (log_prime_pos _).le
    · rw [pow_mul, show (frob v)^e = 1 from pow_card_eq_one,one_pow,one_smul]
      exact hx σ i
  intro r hr
  by_cases hr' : r ∈ R
  · obtain ⟨i,n,hn⟩ := cover σ r hr
    have hn₀ : 0 ≤ n := by
      by_contra! h
      have lt : r < (D σ i).lo :=
        (hr'.2.trans_eq hi).trans_le (ha (σ,i) (Finset.mem_univ _))
      exact lt.not_ge (hn.1.trans (mul_le_of_le_one_left hr.le
        (zpow_le_one_of_nonpos₀ hp.le (mul_nonpos_of_nonneg_of_nonpos (by positivity) h.le))))
    obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hn₀
    rw [← Int.natCast_mul,zpow_natCast] at hn
    have lt : e*n < N := by
      by_contra! ge
      exact hN.not_ge ((mul_le_mul (pow_le_pow_right₀ hp.le ge) hr'.1 R.pos.le
        (pow_pos pp _).le).trans (hn.2.le.trans (hz i (Finset.mem_univ _))))
    have hg : n < N := lt_of_le_of_lt (Nat.le_mul_of_pos_left n he) lt
    refine ⟨⟨i,n,hg.trans (Nat.lt_succ_self _)⟩, Finset.mem_univ _, ?_⟩
    rw [R.up_of_mem _ _ hr']
    exact ((D σ i).up_of_mem _ _ hn).ge
  · exact ⟨(z,0), Finset.mem_univ _,
      (R.up_of_notMem _ _ hr').trans_le ((hf _).le hr)⟩

end Erdos364.Relative.Neutral
