/-! Takes a file and gives the number by which it is known elsewhere: SHA-256, as FIPS 180-4 has it. -/

set_option autoImplicit false

namespace Cscl

def primes : Array Nat := (Array.range 312).filter fun n => 2 ≤ n && (List.range n).all fun d => d < 2 || n % d != 0

/-- The first 32 bits of the rootFraction of a root of a prime: of the square root (`power` 2) or the cube root (3). -/
def rootFraction (power p : Nat) : UInt32 := Id.run do
  let want := p <<< (32 * power)
  let mut low := 0
  let mut high := (p + 1) <<< 32
  for _ in [0:48] do
    let mid := (low + high) / 2
    if mid ^ power ≤ want then low := mid else high := mid
  return low.toUInt32

def roundConstants : Array UInt32 := primes.map (rootFraction 3)
def initialHash : Array UInt32 := (primes.extract 0 8).map (rootFraction 2)

def rotateRight (x : UInt32) (n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))

/-- One block of 64 bytes, from `at'` on, taken into the state. -/
def compressBlock (state : Array UInt32) (bytes : ByteArray) (at' : Nat) : Array UInt32 := Id.run do
  let mut w : Array UInt32 := Array.mkEmpty 64
  for i in [0:16] do
    let b (k : Nat) := (bytes.get! (at' + 4 * i + k)).toUInt32
    w := w.push ((b 0 <<< 24) ||| (b 1 <<< 16) ||| (b 2 <<< 8) ||| b 3)
  for i in [16:64] do
    let (x, y) := (w[i - 15]!, w[i - 2]!)
    let s := rotateRight x 7 ^^^ rotateRight x 18 ^^^ (x >>> 3)
    let t := rotateRight y 17 ^^^ rotateRight y 19 ^^^ (y >>> 10)
    w := w.push (w[i - 16]! + s + w[i - 7]! + t)
  let mut (a, b, c, d) := (state[0]!, state[1]!, state[2]!, state[3]!)
  let mut (e, f, g, h) := (state[4]!, state[5]!, state[6]!, state[7]!)
  for i in [0:64] do
    let s := rotateRight e 6 ^^^ rotateRight e 11 ^^^ rotateRight e 25
    let one := h + s + ((e &&& f) ^^^ (~~~e &&& g)) + roundConstants[i]! + w[i]!
    let t := rotateRight a 2 ^^^ rotateRight a 13 ^^^ rotateRight a 22
    let two := t + ((a &&& b) ^^^ (a &&& c) ^^^ (b &&& c))
    (h, g, f, e) := (g, f, e, d + one)
    (d, c, b, a) := (c, b, a, one + two)
  return (state.zip #[a, b, c, d, e, f, g, h]).map fun (x, y) => x + y

def sha256 (bytes : ByteArray) : String := Id.run do
  let bits := bytes.size * 8
  let mut whole := bytes.push 0x80
  while whole.size % 64 != 56 do whole := whole.push 0
  for i in [0:8] do whole := whole.push (bits >>> (8 * (7 - i))).toUInt8
  let mut state := initialHash
  for i in [0:whole.size / 64] do state := compressBlock state whole (64 * i)
  let digit (n : UInt32) := (Nat.digitChar n.toNat).toString
  return String.join (state.toList.flatMap fun x => (List.range 8).map fun i => digit ((x >>> (28 - 4 * i).toUInt32) &&& 15))

end Cscl
