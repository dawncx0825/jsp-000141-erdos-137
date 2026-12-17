import ScalarFramePriorInstall
namespace Erdos137.Scalar.Frame.Cold.Prior
open Erdos137.Scalar.Frame.Cold.Shadow
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice SectorTap Cone NumberField Finset Filter Jets
open scoped Classical BigOperators
noncomputable section
variable {K X P S : Type} [Field K] [NumberField K]
  {n : ℕ} {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
  {e h : ℝ} {weight : P → ℝ} {I : P → Fin n → Sector}
  {d : ℕ} {T U : Finset P} {J : Sector}

variable [Finite X] [Nonempty X] {A : Env X} 
  {Q : Type} [Fintype Q] {x : Q → P → X → Vec K n} {H : Q → ℝ} {s : Finset Q}



variable {Y : Type} [Finite Y] [Nonempty Y] {N : Env Y} {y : Q → P → X × Y → Vec K n}
  (F : Fleet A x e H weight I d T J univ) (G : Fleet (A.prod N) y e H weight I d T J univ)
  (C : Q → Circuit K P n e weight I d T J)

variable {R : Type} [Fintype R] (r : R → Query K (Q → Vec K n) J)

variable (a : P → 𝓞 K)  {δ : ℝ} {M : Test K A}
  {M' : Test K (A.prod N)} {D : Test K N}

open Profile
variable [Profiles] [IsGalois ℚ K] {t : ℝ} {ι ι' : Type} [Fintype ι] [Fintype ι']
  (u : ι → Track K A) (q : ∀ i, (u i).Extension N)
  (f : ι' → DigitLabel v κ t (A.prod N)) (b : Bank K N)

variable {c c' ε : ℝ}

theorem advance (B : WindowPrice.System K)
    (lower : Lower K) (hk : 0 < κ) (hu : v.abv (discr K) = 1) (ht : 0 ≤ t)
    (hc : Twins F G C h) (hp : Placement a x y weight T H u f)
    (ha : ∀ j, Allowed (∏ l ∈ T, a l) (r j).m) (hr : ∀ j, (r j).t ≤ h)
    (hb : c' - c ≤ B.C.cost (b.take t) + ε) :
    amount F r B (Track.archive u) c ≤ amount G r B (installed u q f) c' +
      (F.work.err + Track.surcharge u v κ +
        κ * ((Track.archive u).fee / v.place.weight) + ε) :=
  move F G C r a B hk (archive_pure u) (installed_pure u q f) b.taps hc ha hr
    (install a u q f b lower hk hu ht hp) hb

omit [Profiles] [IsGalois ℚ K] [Finite X] [Nonempty X] in
theorem surcharge_le {M : ℝ} (hM : 0 < M) (hk : 0 ≤ κ)
    (hm : ∀ j, M ≤ (u j).band.lo)
    (hu : ∀ j, -Real.log (v.abv (u j).mult) ≤ Real.log v.resPrime.val) :
    Track.surcharge u v κ ≤
      (∑ j, (u j).sector.mass) * (κ * Real.log v.resPrime.val / M) := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left ?_ (u i).sector.mass_pos.le
  rw [div_eq_mul_one_div]
  have hv : 0 ≤ κ * Real.log v.resPrime.val :=
    mul_nonneg hk (log_prime_pos _).le
  refine mul_le_mul (mul_le_mul_of_nonneg_left (hu i) hk) ?_ (u i).band.width_pos.le hv
  exact (sub_le_self _ (one_div_nonneg.mpr (u i).band.hi_pos.le)).trans
    (one_div_le_one_div_of_le hM (hm i))

end
end Erdos137.Scalar.Frame.Cold.Prior
