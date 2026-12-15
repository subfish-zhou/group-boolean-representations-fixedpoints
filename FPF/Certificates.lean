import Std

/-!
# Finite calculations for the primitive cases of the three-color theorem

Run with Lean 4.34.1, for example via lake build FPF.Certificates.
These are executable consistency checks of the tables in the appendix.
No proof term imports their results. The primitive classification is external.

A permutation and a word are arrays indexed from 0. We pull a word back by a
permutation. Taking all elements of the group gives the same orbit either way.
-/

namespace FPF.Certificates
open Std

abbrev Word := Array Nat
abbrev Perms := HashSet Word

def addF (q x y : Nat) : Nat :=
  if q == 8 then x ^^^ y
  else if q == 9 then (x+y)%3 + 3*((x/3+y/3)%3)
  else (x+y)%q

/-- GF(8) uses z³ = z+1. GF(9) uses z² = -1. -/
def mulF (q x y : Nat) : Nat := Id.run do
  if q == 8 then
    let mut a := x
    let mut result := 0
    for i in [0:3] do
      if y.testBit i then result := result ^^^ a
      a := a <<< 1
      if a.testBit 3 then a := a ^^^ 11
    return result
  if q == 9 then
    let a := x % 3
    let b := x / 3
    let c := y % 3
    let d := y / 3
    return (a*c+2*b*d)%3 + 3*((a*d+b*c)%3)
  return (x*y)%q

def points (q : Nat) := (List.range q).toArray

def cyclic (p : Nat) : Perms :=
  .ofArray ((points p).map fun b => (points p).map fun x => (x+b)%p)

def affine (q : Nat) : Perms := Id.run do
  let mut out : Perms := ∅
  for a in [1:q] do
    for b in [0:q] do
      out := out.insert ((points q).map fun x => addF q (mulF q a x) b)
  return out

def specialAffine : Perms := Id.run do
  let mut out : Perms := ∅
  for a in [0:3] do
    for b in [0:3] do
      for c in [0:3] do
        for d in [0:3] do
          if (a*d+2*b*c)%3 == 1 then
            for i in [0:3] do
              for j in [0:3] do
                let g := (points 9).map fun x =>
                  (a*(x%3)+b*(x/3)+i)%3 + 3*((c*(x%3)+d*(x/3)+j)%3)
                out := out.insert g
  return out

/-- The last index q represents infinity. Enumerate all nonsingular matrices. -/
def projective (q : Nat) : Perms := Id.run do
  let mut out : Perms := ∅
  let inv := (points q).map fun x =>
    ((points q).find? (fun t => mulF q x t == 1)).getD 0
  for a in [0:q] do
    for b in [0:q] do
      for c in [0:q] do
        for d in [0:q] do
          if mulF q a d != mulF q b c then
            let g := (points (q+1)).map fun x =>
              let u := if x == q then a else addF q (mulF q a x) b
              let v := if x == q then c else addF q (mulF q c x) d
              if v == 0 then q else mulF q u inv[v]!
            out := out.insert g
  return out

def semi (q : Nat) (H : Perms) : Perms := Id.run do
  let mut out : Perms := ∅
  for h in H do
    let mut g := h
    for _ in [0:(if q == 8 then 3 else 2)] do
      out := out.insert g
      g := g.map fun x =>
        if x == q then q else if q == 8 then mulF q x x else mulF q x (mulF q x x)
  return out

def act (w g : Word) : Word := g.map (fun i => w[i]!)

def orbit (H : Perms) (w : Word) : Perms :=
  H.fold (fun acc g => acc.insert (act w g)) ∅

/-- Assign the next source index an unused target of the same color. -/
def stabilizer (w : Word) : Perms := Id.run do
  let mut partials : Array Word := #[#[]]
  for k in [0:w.size] do
    let mut next := #[]
    for p in partials do
      for i in [0:w.size] do
        if w[i]! == w[k]! && !p.contains i then next := next.push (p.push i)
    partials := next
  return .ofArray partials

def ensure (p : Bool) (msg : String) : IO Unit :=
  unless p do throw (IO.userError msg)

def valid (n : Nat) (H : Perms) : Bool :=
  H.all fun g => g.size == n && (points n).all (fun i => g.contains i)

def positive (name : String) (H : Perms) (seed : String)
    (order orbitSize wordStab joint : Nat) : IO Unit := do
  let w := seed.toList.toArray.map fun c => c.toNat - '0'.toNat
  ensure (H.size == order && valid w.size H && w.count 3 == 1) (name ++ " action")
  let O := orbit H w
  let S := stabilizer w
  let J := S.filter fun p => O.all (fun z => O.contains (act z p))
  ensure (O.size == orbitSize && S.size == wordStab && J.size == joint) (name ++ " counts")
  ensure (J.all H.contains && O.size * J.size == H.size) (name ++ " orbit stabilizer")
  IO.println s!"{name}  {seed}  {H.size}  {O.size}  {S.size}  {J.size}"

/-- The check compares orbit *sets*. Equal numbers of orbits alone would
require a further argument about refinement. -/
def negative (name : String) (H K : Perms) (expected : Array Nat) : IO Unit := do
  let n := expected.size
  ensure (H.size < K.size && H.all K.contains && valid n K) (name ++ " overgroup")
  let mut seen : Perms := ∅
  let mut counts := Array.replicate n 0
  for x in [0:n] do
    for mask in [0:2^(n-1)] do
      let w := (points n).map fun i =>
        if i == x then 3 else if mask.testBit (if i < x then i else i-1) then 1 else 0
      if !seen.contains w then
        let small := orbit H w
        let large := orbit K w
        ensure (small.size == large.size && large.all small.contains) (name ++ " orbit equality")
        for v in small do seen := seen.insert v
        counts := counts.modify (w.count 1) (· + 1)
  ensure (counts == expected && seen.size == n*2^(n-1)) (name ++ " ranks")
  IO.println s!"{name}  {H.size} < {K.size}  {seen.size} flags  {counts}"

def check : IO Unit := do
  let a8 := affine 8
  let p5 := projective 5
  let p8 := projective 8
  let p9 := projective 9
  let g8 := semi 8 p8
  positive "C3" (cyclic 3) "301" 3 3 1 1
  positive "C5" (cyclic 5) "30011" 5 5 4 1
  positive "AGL(1,5)" (affine 5) "30110" 20 10 4 2
  positive "AGL(1,8)" a8 "30000111" 56 56 144 1
  positive "AGammaL(1,8)" (semi 8 a8) "30001011" 168 56 144 3
  positive "PGammaL(2,8)" g8 "300010111" 1512 126 576 12
  positive "AGL(1,9)" (affine 9) "300001111" 72 72 576 1
  positive "ASL(2,3)" specialAffine "301000111" 216 72 576 3
  positive "PGL(2,5)" p5 "300122" 120 60 4 2
  positive "PSL(2,8)" p8 "300010122" 504 252 96 2
  positive "PGL(2,9)" p9 "3000111022" 720 360 288 2
  negative "PGL(2,5)" p5 (stabilizer (Array.replicate 6 0)) #[1,1,1,1,1,1]
  negative "PSL(2,8)" p8 g8 #[1,1,1,1,2,1,1,1,1]
  negative "PGL(2,9)" p9 (semi 9 p9) #[1,1,1,2,3,3,2,1,1,1]

#eval check

end FPF.Certificates
