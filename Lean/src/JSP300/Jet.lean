/-
The two error inequalities follow OpenAI math d8a83e95,
OAI/NumberTheory/Beal/Jets.lean, Apache 2.0. We allow any isometric
field map and work directly with integral norms.
-/
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Tactic.Ring

namespace Erdos364
open IsUltrametricDist

variable {K L : Type*} [NormedField K] [NormedField L]

structure Jet (K L : Type*) [NormedField K] [NormedField L] where
  f : K →+* L
  iso (x : K) : ‖f x‖ = ‖x‖
  D : K → L
  add (x y : K) : ‖D (x+y)-D x-D y‖ ≤ max ‖x‖ ‖y‖
  mul (x y : K) : ‖D (x*y)-f x*D y-f y*D x‖ ≤ ‖x‖*‖y‖

namespace Jet
variable [IsUltrametricDist K] [IsUltrametricDist L]
  {J : Jet K L} {x y : K} {u v : L}

def Tracks (J : Jet K L) (x : K) (u : L) : Prop := ‖x‖ ≤ 1 ∧ ‖J.D x-u‖ ≤ 1

def Good (J : Jet K L) (x : K) : Prop := J.Tracks x 0

omit [IsUltrametricDist K] [IsUltrametricDist L] in
lemma mul_bound {F : Type*} [NormedField F] {a b : F} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ‖a*b‖ ≤ 1 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hb).trans ha

omit [IsUltrametricDist K] [IsUltrametricDist L] in
lemma plus {F : Type*} [NormedField F] [IsUltrametricDist F] {a b : F}
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a+b‖ ≤ 1 :=
  (norm_add_le_max a b).trans (max_le ha hb)

omit [IsUltrametricDist K] [IsUltrametricDist L] in
lemma D_zero (J : Jet K L) : J.D 0 = 0 := by simpa using J.add 0 0

omit [IsUltrametricDist K] [IsUltrametricDist L] in
lemma good_one (J : Jet K L) : J.Good 1 := by
  exact ⟨norm_one.le,by simpa using J.mul 1 1⟩

lemma Tracks.add (hx : J.Tracks x u) (hy : J.Tracks y v) : J.Tracks (x+y) (u+v) := by
  refine ⟨plus hx.1 hy.1,?_⟩
  have h := (J.add x y).trans (max_le hx.1 hy.1)
  convert plus (plus h hx.2) hy.2 using 2
  ring

omit [IsUltrametricDist K] in
lemma Tracks.mul (hx : J.Tracks x u) (hy : J.Tracks y v) :
    J.Tracks (x*y) (J.f x*v+J.f y*u) := by
  refine ⟨mul_bound hx.1 hy.1,?_⟩
  have h := (J.mul x y).trans (by rw [← norm_mul]; exact mul_bound hx.1 hy.1 : ‖x‖*‖y‖ ≤ 1)
  have h1 := mul_bound (show ‖J.f x‖ ≤ 1 by rw [J.iso]; exact hx.1) hy.2
  have h2 := mul_bound (show ‖J.f y‖ ≤ 1 by rw [J.iso]; exact hy.1) hx.2
  convert plus (plus h h1) h2 using 2
  ring

omit [IsUltrametricDist K] in
lemma Tracks.neg (hx : J.Tracks x u) : J.Tracks (-x) (-u) := by
  have hn : ‖-x‖ ≤ 1 := by rw [norm_neg]; exact hx.1
  refine ⟨hn,?_⟩
  have h := (J.add (-x) x).trans (max_le hn hx.1)
  rw [neg_add_cancel,J.D_zero] at h
  have h' := plus h hx.2
  rw [← norm_neg] at h'
  convert h' using 2
  ring

lemma Good.add (hx : J.Good x) (hy : J.Good y) : J.Good (x+y) := by
  simpa [Good] using Tracks.add hx hy

omit [IsUltrametricDist K] in
lemma Good.mul (hx : J.Good x) (hy : J.Good y) : J.Good (x*y) := by
  simpa [Good] using Tracks.mul hx hy

omit [IsUltrametricDist K] in
lemma Good.neg (hx : J.Good x) : J.Good (-x) := by simpa [Good] using Tracks.neg hx

def integral (J : Jet K L) : Subring K where
  carrier := {x | J.Good x}
  one_mem' := J.good_one
  zero_mem' := by simp [Good,Tracks,D_zero]
  add_mem' := fun hx hy => Good.add hx hy
  neg_mem' := fun hx => Good.neg hx
  mul_mem' := fun hx hy => Good.mul hx hy

omit [IsUltrametricDist K] in
lemma Tracks.solve (ht : J.Tracks x u) (hx : J.Good x) : ‖u‖ ≤ 1 := by
  have hh := hx.2
  rw [sub_zero] at hh
  have h := plus hh (show ‖-(J.D x-u)‖ ≤ 1 by rw [norm_neg]; exact ht.2)
  simpa using h

end Jet
end Erdos364
