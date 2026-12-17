import ScalarFrameCarryShares
namespace Erdos137.Scalar.Frame.Cold.Prior.Carry
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Shadow
open Real (log)
open scoped Classical BigOperators
noncomputable section
variable {R F : Type} [CommRing R] [Field F]

variable {K : Type} [Field K] [NumberField K] {δ : 𝓞 K} {I : Type} [Fintype I]
  {n : ℕ}

namespace Pool
open Erdos137.Up
variable {J : Type} [Fintype J] {Z : ℕ}
  {T : Finset (FinPlace K)} {v : FinPlace K} {d a b : ℕ} {C ε : ℝ}

theorem count_le (l : Leaves J Z) : count l ≤ denom J Z := by
  rw [← sum_count]
  exact Finset.single_le_sum (f := count) (fun _ _ => Nat.zero_le _) (mem_univ l)

theorem wd_le {p i j : ℕ} (hp : 0 < p) (h : i ≤ j) :
    Shear.unitWidth n i p ≤ Shear.unitWidth n j p :=
  mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _))
    (Real.log_nonneg (by exact_mod_cast (show 1 ≤ p from hp)))

structure Kit (T : Finset (FinPlace K)) (v : FinPlace K) (J : Type) [Fintype J]
    (Z n d : ℕ) (C ε : ℝ) where
  ctx : Context K (Places T)
  label_eq : ctx.v = label v T
  short : Within (RingOfIntegers.basis K) (log ((v.resPrime.val * support T)^2 : ℕ)) ctx.δ
  closed : Closed T
  he : v.e = 1
  hf : v.f = 1
  hn : 0 < n
  hd : denom J Z*d ≤ n
  top : ∀ l : Leaves J Z, Shear.Box K n (count l*d) v.resPrime.val
    ((Nat.mul_le_mul_right d (count_le l)).trans hd) C ε

theorem kits (K : Type) [Field K] [NumberField K] (hε : 0 < ε) :
    ∃ k : ℕ, 0 < k ∧ ∃ C W : ℝ, 0 < C ∧
      ∀ (T : Finset (FinPlace K)) (v : FinPlace K) (J : Type) [Fintype J] (Z n d : ℕ),
      Closed T → v ∉ T → v.e = 1 → v.f = 1 →
      denom J Z*d ≤ n → k < n → W ≤ Shear.unitWidth n d v.resPrime.val →
      2*(Module.finrank ℚ K:ℝ)*Shear.unitWidth n (denom J Z*d) v.resPrime.val ≤ log v.resPrime.val →
      (k:ℝ)*log v.resPrime.val ≤ ε/3*((n:ℝ)-k) → Nonempty (Kit T v J Z n d C ε) := by
  obtain ⟨k,hk,C,W,hC,h⟩ := Shear.boxes K hε
  refine ⟨k,hk,C,W,hC,?_⟩
  intro T v J hJ Z n d hT hnot he hf hd hkn hw hρ hδ
  obtain ⟨c,hc,hs⟩ := build (mt (hT.dvd_iff v).mp hnot) he hf
  refine ⟨⟨c,hc,hs,hT,he,hf,hk.trans hkn,hd,fun l => Classical.choice ?_⟩⟩
  have hh := Nat.mul_le_mul_right d (count_le l)
  exact h n (count l*d) _ (hh.trans hd) v.resPrime.property hkn
    (hw.trans (wd_le v.resPrime.property.pos (Nat.le_mul_of_pos_left d (count_pos l))))
    ((mul_le_mul_of_nonneg_left (wd_le v.resPrime.property.pos hh) (by positivity)).trans hρ)
    hδ

namespace Kit
variable (r : Kit T v J Z n d C ε) (l : Leaves J Z)

abbrev low (v : FinPlace K) (T : Finset (FinPlace K)) (a b : ℕ) :=
  modulus v T (count l*a) (count l*b)

abbrev Symbols (v : FinPlace K) (T : Finset (FinPlace K)) (n a b : ℕ) :=
  (Fin n → ModO K (low l v T a b)) × (Fin (count l*d) → ModO K v.resPrime.val)

def signal (a b : ℕ) (x : Symbols (d:=d) l v T n a b) : Vec K n :=
  Shear.merge (r.top l).s x

def matrix : (Vec K n) →ₗ[𝓞 K] Vec K n :=
  Shear.lin ((Nat.mul_le_mul_right d (count_le l)).trans r.hd) (r.top l).U

theorem valid_signal [IsGalois ℚ K] (a b : ℕ) :
    Function.Bijective (fun x => r.ctx.reduce r.hn
      (depths T n (count l*d) (count l*a) (count l*b))
       (r.matrix l (r.signal l a b x))) ∧
    r.ctx.logSize (depths T n (count l*d) (count l*a) (count l*b)) =
      Module.finrank ℚ K * (n * (portion l * amount v T n (denom J Z*d)
        (denom J Z*a) (denom J Z*b))) := by
  rw [← portion_amount]
  exact book r.closed r.he r.hf r.label_eq r.hn _ (r.top l) _ _

theorem signal_arch (a b : ℕ) (x : Symbols (d:=d) l v T n a b) (i : Fin n) (σ : K →+* ℂ) :
    ‖σ (r.signal l a b x i)‖ ≤ C * Real.exp (portion l * amount v T n (denom J Z*d)
        (denom J Z*a) (denom J Z*b)) := by
  rw [← portion_amount]
  let _ : NeZero (low l v T a b) := ⟨(modulus_pos ..).ne'⟩
  exact (r.top l).arch (low l v T a b) x i σ

theorem signal_power (a b : ℕ) [Fintype (ModO K (low l v T a b))]
    [Fintype (ModO K v.resPrime.val)] :
    (𝔼 x, Width.ms (r.signal l a b x)) ≤
    Real.exp (portion l * amount v T n (denom J Z*d) (denom J Z*a) (denom J Z*b) +
      Width.sphereTerm K + ε)^2 := by
  rw [← portion_amount]
  let _ : NeZero (low l v T a b) := ⟨(modulus_pos ..).ne'⟩
  exact (r.top l).rms (low l v T a b)


variable [IsGalois ℚ K]
abbrev extent (T : Finset (FinPlace K)) (n d a b : ℕ) :=
  depths T n (count l*d) (count l*a) (count l*b)

def places (a b : ℕ) :
    Symbols (d:=d) l v T n a b ≃ r.ctx.Global r.hn (extent l T n d a b) :=
  Equiv.ofBijective _ (r.valid_signal l a b).1

def reduceAt (i : Places T) (k : ℕ) :
    Local.Layers (r.ctx.divides i) (r.ctx.simple i) r.hn k ≃
      (Fin k → Local.FieldAt (r.ctx.v i)) := by
  let _ := Local.domain (r.ctx.divides i) (r.ctx.simple i) r.hn
  exact ((Local.model (r.ctx.divides i) (r.ctx.simple i) r.hn).s.digits k).symm

def digits (a b : ℕ) :
    Symbols (d:=d) l v T n a b ≃
      ∀ i, Fin (extent l T n d a b i) → Local.FieldAt (r.ctx.v i) :=
  (r.places l a b).trans (Equiv.piCongrRight (fun i => r.reduceAt i _))

theorem digits_eval (a b : ℕ) (x : Symbols (d:=d) l v T n a b) (i : Places T) :
    let _ := Local.domain (r.ctx.divides i) (r.ctx.simple i) r.hn
    let M := Local.model (r.ctx.divides i) (r.ctx.simple i) r.hn
    r.digits l a b x i = M.s.parse
      (Polynomial.evaluate M.r M.s.T n (r.matrix l (r.signal l a b x))) (extent l T n d a b i) :=
  rfl

def separate (a b : ℕ) :
    (∀ j : Leaves J Z, Symbols (d:=d) j v T n a b) ≃
      ∀ i, ∀ j : Leaves J Z, Fin (extent j T n d a b i) → Local.FieldAt (r.ctx.v i) :=
  (Equiv.piCongrRight (fun j => r.digits j a b)).trans (Equiv.piComm _)

end Kit
end Pool

end
end Erdos137.Scalar.Frame.Cold.Prior.Carry
