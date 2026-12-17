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
theorem upper (d : Int) (L : Laws) (h : valid d L) :
    ∃ i j k : Bool, ∀ p : Plan, 4 * score d L p ≤ 5 * score d L (fixed i j k) := by sorry
theorem sharp :
    valid 2 grid ∧ 0 < denominator 2 grid ∧
    128 * score 2 grid (fixed true false true) = denominator 2 grid ∧
    (∀ i j k : Bool, score 2 grid (fixed i j k) ≤ score 2 grid (fixed true false true)) ∧
    512 * score 2 grid heads = 5 * denominator 2 grid ∧
    (∀ p : Plan, score 2 grid p ≤ score 2 grid heads) := by sorry
end ThreeTosses
