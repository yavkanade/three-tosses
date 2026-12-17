module
public import Std
@[expose] public section
namespace ThreeTosses
structure Atom where
  x : Int
  y : Int
  pos : Nat
  neg : Nat
abbrev Laws := List Atom
def mass (L : Laws) := (L.map Atom.pos).sum
def diff (L : Laws) (g : Atom → Int) : Int :=
  (L.map fun z => ((z.pos : Int) - z.neg) * g z).sum
def coord (i : Bool) (z : Atom) : Int := if i then z.x else z.y
def valid (d : Int) (L : Laws) : Prop :=
  0 < d ∧ 0 < mass L ∧ mass L = (L.map Atom.neg).sum ∧
  (∀ z ∈ L, -d ≤ 2*z.x ∧ 2*z.x ≤ d ∧ -d ≤ 2*z.y ∧ 2*z.y ≤ d) ∧
  ∀ i : Bool, ∀ f : Int → Int, diff L (fun z => f (coord i z)) = 0
structure Plan where
  first : Bool
  second : Bool → Bool
  last : Bool → Bool → Bool
def fixed (i j k : Bool) : Plan := ⟨i, fun _ => j, fun _ _ => k⟩
def face (d : Int) (i a : Bool) (z : Atom) : Int :=
  if a then d + coord i z else d - coord i z
def gap (d : Int) (L : Laws) (i j k a b c : Bool) : Int :=
  diff L (fun z => face d i a z * face d j b z * face d k c z)
def mag (x : Int) := max x (-x)
def pair (d : Int) (L : Laws) (i j k a b : Bool) : Int :=
  mag (gap d L i j k a b true) + mag (gap d L i j k a b false)
def score (d : Int) (L : Laws) (p : Plan) : Int :=
  pair d L p.first (p.second true) (p.last true true) true true +
  pair d L p.first (p.second true) (p.last true false) true false +
  (pair d L p.first (p.second false) (p.last false true) false true +
  pair d L p.first (p.second false) (p.last false false) false false)
def denominator (d : Int) (L : Laws) : Int := 2 * (mass L : Int) * (2*d)^3
def grid : Laws :=
  [⟨-1,-1,9,0⟩, ⟨-1,0,0,24⟩, ⟨-1,1,15,0⟩,
   ⟨0,-1,0,24⟩, ⟨0,0,64,0⟩, ⟨0,1,0,40⟩,
   ⟨1,-1,15,0⟩, ⟨1,0,0,40⟩, ⟨1,1,25,0⟩]
def heads : Plan := ⟨true, fun _ => false, fun a b => a || !b⟩
def flip (a : Bool) (x : Int) := if a then x else -x
def third (m r : Int) (a b c : Bool) :=
  flip b (flip a m + flip c m + flip a (flip c r))
def cont (m r : Int) (a : Bool) := max (mag m) (mag (m + flip a r))
def cross (d : Int) (L : Laws) (i : Bool) :=
  diff L (fun z => d * coord i z * coord (!i) z)
def skew (L : Laws) (i : Bool) :=
  diff L (fun z => coord i z * coord i z * coord (!i) z)
def value (d : Int) (L : Laws) (i a : Bool) :=
  cont (cross d L i) (skew L i) a
theorem branch (m r : Int) (a b : Bool) :
    mag (third m r a b true) + mag (third m r a b false) = 2 * cont m r a := by
  cases a <;> cases b <;> simp [mag, third, cont, flip] <;> omega
theorem rangeThree (m r : Int) (a : Bool) :
    cont m r a ≤ 3 * cont m r (!a) := by
  cases a <;> simp [cont, mag, flip] <;> omega
theorem fourBound (u v x y : Int)
    (hu : u ≤ 3*v) (hv : v ≤ 3*u) (hx : x ≤ 3*y) (hy : y ≤ 3*x) :
    2 * (max u x + max u y + (max v x + max v y)) ≤ 5 * max (u+v) (x+y) := by
  omega
theorem splitDiff (L : Laws) (f g : Atom → Int) :
    diff L (fun z => f z + g z) = diff L f + diff L g := by
  induction L with
  | nil => simp [diff]
  | cons z L ih =>
    simp only [diff, List.map_cons, List.sum_cons, Int.mul_add] at *
    omega
theorem flipDiff (L : Laws) (a : Bool) (f : Atom → Int) :
    diff L (fun z => flip a (f z)) = flip a (diff L f) := by
  cases a
  · induction L with
    | nil => simp [diff, flip]
    | cons z L ih =>
      simp only [diff, List.map_cons, List.sum_cons, flip, Bool.false_eq_true, ite_false, Int.mul_neg] at *
      omega
  · simp [flip]
theorem expand (d x y : Int) (a b c : Bool) :
    (d + flip a x) * (d + flip b y) * (d + flip c x) =
    (d + flip a x) * d * (d + flip c x) + d * flip b y * d +
    third (d*x*y) (x*x*y) a b c := by
  cases a <;> cases b <;> cases c <;> simp [third, flip] <;> grind
theorem faceEq (d : Int) (i a : Bool) (z : Atom) :
    face d i a z = d + flip a (coord i z) := by
  cases a <;> simp [face, flip, Int.sub_eq_add_neg]
theorem mixed (d : Int) (L : Laws) (h : valid d L) (i a b c : Bool) :
    gap d L i (!i) i a b c = third (cross d L i) (skew L i) a b c := by
  have hm := h.2.2.2.2
  have h1 := hm i (fun x => (d + flip a x) * d * (d + flip c x))
  have h2 := hm (!i) (fun y => d * flip b y * d)
  simp only [gap, faceEq, expand, splitDiff, h1, h2, Int.zero_add]
  simp only [third, splitDiff, flipDiff, cross, skew]
theorem pureGap (d : Int) (L : Laws) (h : valid d L) (i a b c : Bool) :
    gap d L i i i a b c = 0 := by
  simp only [gap, faceEq]
  exact h.2.2.2.2 i (fun x => (d + flip a x) * (d + flip b x) * (d + flip c x))
theorem firstSwap (d : Int) (L : Laws) (i j k a b c : Bool) :
    gap d L i j k a b c = gap d L j i k b a c := by
  unfold gap
  congr 1
  funext z
  rw [Int.mul_comm (face d i a z) (face d j b z)]
theorem lastSwap (d : Int) (L : Laws) (i j k a b c : Bool) :
    gap d L i j k a b c = gap d L i k j a c b := by
  unfold gap
  congr 1
  funext z
  rw [Int.mul_assoc, Int.mul_comm (face d j b z), Int.mul_assoc]
theorem extendFirst (d : Int) (L : Laws) (h : valid d L) (i a b : Bool) :
    pair d L i (!i) i a b = 2 * value d L i a := by
  simp only [pair, mixed d L h, branch, value]
theorem extendSecond (d : Int) (L : Laws) (h : valid d L) (i a b : Bool) :
    pair d L i (!i) (!i) a b = 2 * value d L (!i) b := by
  have e := extendFirst d L h (!i) b a
  simp only [Bool.not_not] at e
  unfold pair
  rw [firstSwap, firstSwap d L i (!i) (!i) a b false]
  exact e
theorem repeated (d : Int) (L : Laws) (h : valid d L) (i a b : Bool) :
    pair d L i i (!i) a b =
    2 * mag (third (cross d L i) (skew L i) a true b) := by
  unfold pair
  rw [lastSwap, lastSwap d L i i (!i) a b false, mixed d L h, mixed d L h]
  simp [third, mag, flip]
  omega
theorem purePair (d : Int) (L : Laws) (h : valid d L) (i a b : Bool) :
    pair d L i i i a b = 0 := by
  simp [pair, pureGap d L h, mag]
theorem repeatBound (d : Int) (L : Laws) (h : valid d L) (i k a b : Bool) :
    pair d L i i k a b ≤ 2 * mag (third (cross d L i) (skew L i) a true b) := by
  by_cases hk : k = i
  · rw [hk, purePair d L h]
    unfold mag
    omega
  · have e : k = !i := by cases k <;> cases i <;> simp_all
    rw [e, repeated d L h]
    exact Int.le_refl _
theorem switchBound (d : Int) (L : Laws) (h : valid d L) (i k a b : Bool) :
    pair d L i (!i) k a b ≤ 2 * max (value d L i a) (value d L (!i) b) := by
  by_cases hk : k = i
  · rw [hk, extendFirst d L h]
    omega
  · have e : k = !i := by cases k <;> cases i <;> simp_all
    rw [e, extendSecond d L h]
    omega
def rowMax (d : Int) (L : Laws) (i a : Bool) :=
  2 * (max (value d L i a) (value d L (!i) true) +
       max (value d L i a) (value d L (!i) false))
theorem rowBound (d : Int) (L : Laws) (h : valid d L) (i j k l a : Bool) :
    pair d L i j k a true + pair d L i j l a false ≤ rowMax d L i a := by
  unfold rowMax
  by_cases hj : j = i
  · rw [hj]
    have t := repeatBound d L h i k a true
    have f := repeatBound d L h i l a false
    have sum : mag (third (cross d L i) (skew L i) a true true) +
        mag (third (cross d L i) (skew L i) a true false) = 2 * value d L i a :=
      branch _ _ _ _
    omega
  · have e : j = !i := by cases j <;> cases i <;> simp_all
    rw [e]
    have t := switchBound d L h i k a true
    have f := switchBound d L h i l a false
    omega
def both (d : Int) (L : Laws) (i : Bool) := value d L i true + value d L i false
theorem scale (d : Int) (L : Laws) (i : Bool) :
    value d L i true ≤ 3 * value d L i false ∧
    value d L i false ≤ 3 * value d L i true :=
  ⟨rangeThree _ _ true, rangeThree _ _ false⟩
theorem policyBound (d : Int) (L : Laws) (h : valid d L) (p : Plan) :
    4 * score d L p ≤ 5 * (4 * max (both d L p.first) (both d L (!p.first))) := by
  have r := rowBound d L h p.first (p.second true) (p.last true true) (p.last true false) true
  have s := rowBound d L h p.first (p.second false) (p.last false true) (p.last false false) false
  have b := fourBound _ _ _ _ (scale d L p.first).1 (scale d L p.first).2
    (scale d L (!p.first)).1 (scale d L (!p.first)).2
  unfold score both
  unfold rowMax at r s
  omega
theorem fixedScore (d : Int) (L : Laws) (h : valid d L) (i : Bool) :
    score d L (fixed i (!i) i) = 4 * both d L i := by
  simp only [fixed, score, extendFirst d L h, both]
  omega
theorem upper (d : Int) (L : Laws) (h : valid d L) :
    ∃ i j k : Bool, ∀ p : Plan, 4 * score d L p ≤ 5 * score d L (fixed i j k) := by
  have e : ∀ p : Plan, 4 * score d L p ≤ 5 * (4 * max (both d L true) (both d L false)) := by
    intro p
    have b := policyBound d L h p
    cases hi : p.first <;> rw [hi] at b <;> simp only [Bool.not_false, Bool.not_true] at b <;> omega
  by_cases b : both d L false ≤ both d L true
  · refine ⟨true, false, true, fun p => ?_⟩
    have t : score d L (fixed true false true) = 4 * both d L true := fixedScore d L h true
    have := e p
    omega
  · refine ⟨false, true, false, fun p => ?_⟩
    have t : score d L (fixed false true false) = 4 * both d L false := fixedScore d L h false
    have := e p
    omega
theorem gridValid : valid 2 grid := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · simp [grid]
  · intro i f
    cases i <;> simp [diff, grid, coord] <;> omega
set_option maxHeartbeats 1500000 in
theorem gridScores :
    denominator 2 grid = 16384 ∧ score 2 grid heads = 160 ∧
    score 2 grid (fixed true false true) = 128 ∧
    (∀ i j k : Bool, score 2 grid (fixed i j k) ≤ 128) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro i j k
  cases i <;> cases j <;> cases k <;> decide
theorem sharp :
    valid 2 grid ∧ 0 < denominator 2 grid ∧
    128 * score 2 grid (fixed true false true) = denominator 2 grid ∧
    (∀ i j k : Bool, score 2 grid (fixed i j k) ≤ score 2 grid (fixed true false true)) ∧
    512 * score 2 grid heads = 5 * denominator 2 grid ∧
    (∀ p : Plan, score 2 grid p ≤ score 2 grid heads) := by
  obtain ⟨den, ad, fix, bound⟩ := gridScores
  refine ⟨gridValid, by omega, by omega, ?_, by omega, ?_⟩
  · intro i j k
    rw [fix]
    exact bound i j k
  · intro p
    obtain ⟨i, j, k, h⟩ := upper 2 grid gridValid
    have := h p
    have := bound i j k
    omega
end ThreeTosses
