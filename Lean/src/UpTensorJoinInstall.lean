import UpTensorJoinMove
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

variable (a : Q → P → 𝓞 K)  {δ : ℝ} {M : Test K A}
  {M' : Test K (A.prod N)} {D : Test K N}

open Profile
variable [Profiles] [IsGalois ℚ K] {t : ℝ} {ι ι' : Type} [Fintype ι] [Fintype ι']
  (u : ι → Track K A) (q : ∀ i, (u i).Extension N)
  (f : ι' → DigitLabel v κ t (A.prod N)) (b : Bank K N)

structure rowPlacement (a : Q → P → 𝓞 K) (x : Q → P → X → Vec K n)
    (y : Q → P → X × Y → Vec K n) (weight : P → ℝ) (T : Finset P) (H : Q → ℝ)
    (u : ι → Track K A) (f : ι' → DigitLabel v κ t (A.prod N)) : Prop where
  low : ∀ j, (u j).height ≤ t
  sep : ∀ x y, (∀ j, (f j).value x = (f j).value y) → x.2 = y.2
  high : ∀ l ∈ T, ∀ k, weight l = 1/(2:ℝ)^k → ∀ i, levelTop (H i) k ≤ t
  change : ∀ l ∈ T, ∀ i, ∃ d : Y → Vec K n, ∀ z r,
    y i l z r - a i l * x i l z.1 r = d z.2 r

omit [Fintype Q] in
theorem rowInstall (lower : Lower K) (hk : 0 < κ) (hu : v.abv (discr K) = 1)
    (ht : 0 ≤ t) (hp : rowPlacement a x y weight T H u f) :
    rowShift v κ (Track.surcharge u v κ) a x y weight T H
      (Track.archive u) (installed u q f) (b.take t) := by
  intro L
  refine ⟨Track.trimmed u L,Track.restore u,?_⟩
  intro W z hz
  rw [installed,Test.read_add,World.sees_sup] at hz
  have hd := DigitLabel.decode f lower hk hu ht hp.sep hz.2
  refine ⟨Track.refresh_seen u q hp.low hd hz.1,?_,?_⟩
  · rw [b.read]
    exact World.sees_tap.mpr ⟨hz.2.assigns.map (.of_forall fun _ => Env.local_snd),hd⟩
  intro i l hl k hw
  obtain ⟨d,he⟩ := hp.change l hl i
  simp only [he]
  exact (hd.map (fun _ => d)).cool (by simpa using hp.high l hl k hw i)



variable {c c' ε : ℝ}

theorem rowAdvance (B : WindowPrice.System K)
    (lower : Lower K) (hk : 0 < κ) (hu : v.abv (discr K) = 1) (ht : 0 ≤ t)
    (hc : Twins F G C h) (hp : rowPlacement a x y weight T H u f)
    (ha : ∀ j, Decodes (fun q => ∏ l ∈ T, a q l) (r j)) (hr : ∀ j, (r j).t ≤ h)
    (hb : c' - c ≤ B.C.cost (b.take t) + ε) :
    amount F r B (Track.archive u) c ≤ amount G r B (installed u q f) c' +
      (F.work.err + Track.surcharge u v κ +
        κ * ((Track.archive u).fee / v.place.weight) + ε) :=
  rowMove F G C r a B hk (archive_pure u) (installed_pure u q f) b.taps hc ha hr
    (rowInstall a u q f b lower hk hu ht hp) hb


end
end Erdos137.Scalar.Frame.Cold.Prior

#print axioms Erdos137.Scalar.Frame.Cold.Prior.rowInstall
#print axioms Erdos137.Scalar.Frame.Cold.Prior.rowAdvance
