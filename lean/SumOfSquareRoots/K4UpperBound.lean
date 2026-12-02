import Mathlib
import SumOfSquareRoots.Basic

namespace SumOfSquareRoots

/-!
# Explicit Compact Quadratic Family for $k = 4$: $r(n, 4) = O(n^{-15/2})$

We formalize our compact explicit quadratic polynomial family at parameter $u = 5$,
improving the Qian & Wang (*IPL* 2006) bound $r(n, 4) = O(n^{-13/2})$ by a full factor of $n$.
The six distinct rational nodes (all $\le 32$ bits) are:
  `t₁ = -11/4`, `t₂ = -7/4`, `t₃ = 1/8`,
  `t₄ = -1950401/4041576`, `t₅ = -2304476651/923949684`, `t₆ = -182532769/1258501356`,
with exact rational weights `(w₁, w₂, w₃, w₄, w₅, w₆)` of signature `(+4, -2)`
(`w₁, w₃, w₅, w₆ > 0`, `w₂, w₄ < 0`), common weight denominator `W` (362 bits), and `c = 10`.
All proofs use pure polynomial squaring (`sqrt_one_add_approx8`) and exact rational algebra
(zero calculus, purely kernel-verified).
-/

/-- Degree-8 polynomial in `w = z^2` matching `sqrt(1 + z + z^2/5) + sqrt(1 - z + z^2/5)` up to `O(w^9)`. -/
noncomputable def Qpair8 (w : ℝ) : ℝ :=
  2 - (1 / 20 : ℝ) * w - (21 / 1600 : ℝ) * w ^ 2 - (261 / 64000 : ℝ) * w ^ 3
    - (2921 / 2048000 : ℝ) * w ^ 4 - (221407 / 409600000 : ℝ) * w ^ 5
    - (7096321 / 32768000000 : ℝ) * w ^ 6 - (118346893 / 1310720000000 : ℝ) * w ^ 7
    - (16266193469 / 419430400000000 : ℝ) * w ^ 8

/-- Exact rational weights of the compact `u = 5`, `k = 4` family (signature `(+4, -2)`). -/
noncomputable def k4w1 : ℝ := (1468946268354222203714477 : ℝ) / 8166846741264403218074360
noncomputable def k4w2 : ℝ := -(1571910351634112954924275 : ℝ) / 5335346616923186045383584
noncomputable def k4w3 : ℝ := (186562317217814712413593600 : ℝ) / 278694147968246229075791301
noncomputable def k4w4 : ℝ := -(18680398704000093753745859814780430929503232000 : ℝ) / 11704381132439508645868967321510637674737808119
noncomputable def k4w5 : ℝ := (15590288494505232642605784183408128526299756752826067 : ℝ) / 39222871242966832487464894278960208205340829377888160
noncomputable def k4w6 : ℝ := (135610000534234274755503134152546036844359642466234373 : ℝ) / 51292097167916259506059036861550103992890802543713480

/-- Common denominator `W` and integer leading amplitudes `A_i = W * |w_i|` (`c = 10`). -/
def k4W : ℕ := 9094250254557411281239535807589500589789003829219025224031628690202790866619774564972370229494719796191022240
def k4A1 : ℕ := 1635755561251451874801414180884751155392751538233785579421678767093805147157225938389311137276615821426214268
def k4A2 : ℕ := 2679365960994277855708324438603143359760689005953240271331723488702375478923917804536712040981631316860360875
def k4A3 : ℕ := 6087836480306158875583358469901014373316360372139473572566820508395168103745958629243582989532297703358464000
def k4A4 : ℕ := 14514583791042212563549022556190316648405099479890083746618328544377076663395129627360957980860260480286720000
def k4A5 : ℕ := 3614778332557717425710481564881780987394140247319915874098557875713226533899247884451386479497134506590781163
def k4A6 : ℕ := 24044079887035984805641164394304914671640543986588199439926252262282834090756164109758129874525283358153665924

/-- Exact absolute integer offsets `|q_i| = |20 * t_i| * A_i^2`. -/
def k4q1 : ℕ := 147163294089077877936809334368877110233861111531257776022245440640392933325116214908529493831330859495468005961875617239774749963899605743585152870544422847094016796814396424206248022168697647358758088111966203572670320
def k4q2 : ℕ := 251265068352717652930267929162374085834646873990125073147052659332105888994233013137833204363552002277400492226395950601136203177220069524543932983043065047318300305500390283644713395153044103455667443189034233076796875
def k4q3 : ℕ := 92654382527366201857495088012648052382082233642165280599838797952472148157740707609001545527965807757523801704524302793105111684136891542823646087615795951531577323480167151428331136247082110346218341862201098240000000
def k4q4 : ℕ := 2033350891103890608405136762491848360632349225006341433420557581406015843491419074876957980312620222948277457621299932305361987129821995326083710754873840375340163025834871040892850525692097527898993662799904768000000000
def k4q5 : ℕ := 651804459371853465123073521242149809443025011494142181513342489518840284384792608444581473646080075216615923513474455706253906223643904823025545306088758623661886986636508373079541755071707378646818334386019770806985195
def k4q6 : ℕ := 1677001590072825750320738831508797307234091119229359599880220784909935054482546731810167634263275876109763414291901331452731873745292897609811142099044060857401853301489374192955525765324900818021585594911685083850794480

private lemma k4_poly_expand (w1 w2 w3 w4 w5 w6 c1 c2 c3 c4 c5 c6 w : ℝ) :
    w1 * T8 (c1 * w) + w2 * T8 (c2 * w) + w3 * T8 (c3 * w)
    + w4 * T8 (c4 * w) + w5 * T8 (c5 * w) + w6 * T8 (c6 * w) - Qpair8 w =
    (w1 + w2 + w3 + w4 + w5 + w6 - 2)
    + ((1 / 2 : ℝ) * (w1 * c1 + w2 * c2 + w3 * c3 + w4 * c4 + w5 * c5 + w6 * c6) + 1 / 20) * w
    + (-(1 / 8 : ℝ) * (w1 * c1 ^ 2 + w2 * c2 ^ 2 + w3 * c3 ^ 2 + w4 * c4 ^ 2 + w5 * c5 ^ 2 + w6 * c6 ^ 2) + 21 / 1600) * w ^ 2
    + ((1 / 16 : ℝ) * (w1 * c1 ^ 3 + w2 * c2 ^ 3 + w3 * c3 ^ 3 + w4 * c4 ^ 3 + w5 * c5 ^ 3 + w6 * c6 ^ 3) + 261 / 64000) * w ^ 3
    + (-(5 / 128 : ℝ) * (w1 * c1 ^ 4 + w2 * c2 ^ 4 + w3 * c3 ^ 4 + w4 * c4 ^ 4 + w5 * c5 ^ 4 + w6 * c6 ^ 4) + 2921 / 2048000) * w ^ 4
    + ((7 / 256 : ℝ) * (w1 * c1 ^ 5 + w2 * c2 ^ 5 + w3 * c3 ^ 5 + w4 * c4 ^ 5 + w5 * c5 ^ 5 + w6 * c6 ^ 5) + 221407 / 409600000) * w ^ 5
    + (-(21 / 1024 : ℝ) * (w1 * c1 ^ 6 + w2 * c2 ^ 6 + w3 * c3 ^ 6 + w4 * c4 ^ 6 + w5 * c5 ^ 6 + w6 * c6 ^ 6) + 7096321 / 32768000000) * w ^ 6
    + ((33 / 2048 : ℝ) * (w1 * c1 ^ 7 + w2 * c2 ^ 7 + w3 * c3 ^ 7 + w4 * c4 ^ 7 + w5 * c5 ^ 7 + w6 * c6 ^ 7) + 118346893 / 1310720000000) * w ^ 7
    + (-(429 / 32768 : ℝ) * (w1 * c1 ^ 8 + w2 * c2 ^ 8 + w3 * c3 ^ 8 + w4 * c4 ^ 8 + w5 * c5 ^ 8 + w6 * c6 ^ 8) + 16266193469 / 419430400000000) * w ^ 8 := by
  unfold T8 Qpair8
  ring

/-- Exact algebraic cancellation identity for our compact `u = 5`, `k = 4` family:
    all powers `w^0, w^1, ..., w^7` vanish identically, leaving the exact nonzero `w^8` term! -/
lemma k4_exact_moment_cancellation (w : ℝ) :
    k4w1 * T8 (-(11 / 20 : ℝ) * w)
    + k4w2 * T8 (-(7 / 20 : ℝ) * w)
    + k4w3 * T8 ((1 / 40 : ℝ) * w)
    + k4w4 * T8 (-(1950401 / 20207880 : ℝ) * w)
    + k4w5 * T8 (-(2304476651 / 4619748420 : ℝ) * w)
    + k4w6 * T8 (-(182532769 / 6292506780 : ℝ) * w)
    - Qpair8 w
    = -(161866452303987151320657971 / 8982960457411404238124954419200000 : ℝ) * w ^ 8 := by
  rw [k4_poly_expand]
  have h0 : k4w1 + k4w2 + k4w3 + k4w4 + k4w5 + k4w6 - 2 = 0 := by
    unfold k4w1 k4w2 k4w3 k4w4 k4w5 k4w6; norm_num
  have h1 : (1 / 2 : ℝ) * (k4w1 * -(11 / 20 : ℝ) + k4w2 * -(7 / 20 : ℝ) + k4w3 * (1 / 40 : ℝ)
      + k4w4 * -(1950401 / 20207880 : ℝ) + k4w5 * -(2304476651 / 4619748420 : ℝ)
      + k4w6 * -(182532769 / 6292506780 : ℝ)) + 1 / 20 = 0 := by
    unfold k4w1 k4w2 k4w3 k4w4 k4w5 k4w6; norm_num
  have h2 : -(1 / 8 : ℝ) * (k4w1 * (-(11 / 20 : ℝ)) ^ 2 + k4w2 * (-(7 / 20 : ℝ)) ^ 2 + k4w3 * (1 / 40 : ℝ) ^ 2
      + k4w4 * (-(1950401 / 20207880 : ℝ)) ^ 2 + k4w5 * (-(2304476651 / 4619748420 : ℝ)) ^ 2
      + k4w6 * (-(182532769 / 6292506780 : ℝ)) ^ 2) + 21 / 1600 = 0 := by
    unfold k4w1 k4w2 k4w3 k4w4 k4w5 k4w6; norm_num
  have h3 : (1 / 16 : ℝ) * (k4w1 * (-(11 / 20 : ℝ)) ^ 3 + k4w2 * (-(7 / 20 : ℝ)) ^ 3 + k4w3 * (1 / 40 : ℝ) ^ 3
      + k4w4 * (-(1950401 / 20207880 : ℝ)) ^ 3 + k4w5 * (-(2304476651 / 4619748420 : ℝ)) ^ 3
      + k4w6 * (-(182532769 / 6292506780 : ℝ)) ^ 3) + 261 / 64000 = 0 := by
    unfold k4w1 k4w2 k4w3 k4w4 k4w5 k4w6; norm_num
  have h4 : -(5 / 128 : ℝ) * (k4w1 * (-(11 / 20 : ℝ)) ^ 4 + k4w2 * (-(7 / 20 : ℝ)) ^ 4 + k4w3 * (1 / 40 : ℝ) ^ 4
      + k4w4 * (-(1950401 / 20207880 : ℝ)) ^ 4 + k4w5 * (-(2304476651 / 4619748420 : ℝ)) ^ 4
      + k4w6 * (-(182532769 / 6292506780 : ℝ)) ^ 4) + 2921 / 2048000 = 0 := by
    unfold k4w1 k4w2 k4w3 k4w4 k4w5 k4w6; norm_num
  have h5 : (7 / 256 : ℝ) * (k4w1 * (-(11 / 20 : ℝ)) ^ 5 + k4w2 * (-(7 / 20 : ℝ)) ^ 5 + k4w3 * (1 / 40 : ℝ) ^ 5
      + k4w4 * (-(1950401 / 20207880 : ℝ)) ^ 5 + k4w5 * (-(2304476651 / 4619748420 : ℝ)) ^ 5
      + k4w6 * (-(182532769 / 6292506780 : ℝ)) ^ 5) + 221407 / 409600000 = 0 := by
    unfold k4w1 k4w2 k4w3 k4w4 k4w5 k4w6; norm_num
  have h6 : -(21 / 1024 : ℝ) * (k4w1 * (-(11 / 20 : ℝ)) ^ 6 + k4w2 * (-(7 / 20 : ℝ)) ^ 6 + k4w3 * (1 / 40 : ℝ) ^ 6
      + k4w4 * (-(1950401 / 20207880 : ℝ)) ^ 6 + k4w5 * (-(2304476651 / 4619748420 : ℝ)) ^ 6
      + k4w6 * (-(182532769 / 6292506780 : ℝ)) ^ 6) + 7096321 / 32768000000 = 0 := by
    unfold k4w1 k4w2 k4w3 k4w4 k4w5 k4w6; norm_num
  have h7 : (33 / 2048 : ℝ) * (k4w1 * (-(11 / 20 : ℝ)) ^ 7 + k4w2 * (-(7 / 20 : ℝ)) ^ 7 + k4w3 * (1 / 40 : ℝ) ^ 7
      + k4w4 * (-(1950401 / 20207880 : ℝ)) ^ 7 + k4w5 * (-(2304476651 / 4619748420 : ℝ)) ^ 7
      + k4w6 * (-(182532769 / 6292506780 : ℝ)) ^ 7) + 118346893 / 1310720000000 = 0 := by
    unfold k4w1 k4w2 k4w3 k4w4 k4w5 k4w6; norm_num
  have h8 : -(429 / 32768 : ℝ) * (k4w1 * (-(11 / 20 : ℝ)) ^ 8 + k4w2 * (-(7 / 20 : ℝ)) ^ 8 + k4w3 * (1 / 40 : ℝ) ^ 8
      + k4w4 * (-(1950401 / 20207880 : ℝ)) ^ 8 + k4w5 * (-(2304476651 / 4619748420 : ℝ)) ^ 8
      + k4w6 * (-(182532769 / 6292506780 : ℝ)) ^ 8) + 16266193469 / 419430400000000
      = -(161866452303987151320657971 / 8982960457411404238124954419200000 : ℝ) := by
    unfold k4w1 k4w2 k4w3 k4w4 k4w5 k4w6; norm_num
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8]
  ring

set_option maxHeartbeats 800000 in
/-- Degree-8 polynomial enclosure for the conjugate pair `sqrt(1 + z + z^2/5) + sqrt(1 - z + z^2/5)`
    when `0 ≤ z ≤ 1/10` (`w = z^2 ≤ 1/100`). -/
lemma k4_pair_approx {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1 / 10) :
    |Real.sqrt (1 + z + z ^ 2 / 5) + Real.sqrt (1 - z + z ^ 2 / 5) - Qpair8 (z ^ 2)| ≤
      (1 / 3000 : ℝ) * (z ^ 2) ^ 9 := by
  set w := z ^ 2
  have hw0 : 0 ≤ w := sq_nonneg z
  have hw1 : w ≤ 1 / 100 := by
    calc w = z ^ 2 := rfl
      _ ≤ (1 / 10 : ℝ) ^ 2 := pow_le_pow_left₀ hz0 hz1 2
      _ = 1 / 100 := by norm_num
  have hw2 : w ^ 2 ≤ 1 / 10000 := by
    calc w ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ hw0 hw1 2
      _ = 1 / 10000 := by norm_num
  have hw3 : w ^ 3 ≤ 1 / 1000000 := by
    calc w ^ 3 ≤ (1 / 100 : ℝ) ^ 3 := pow_le_pow_left₀ hw0 hw1 3
      _ = 1 / 1000000 := by norm_num
  have hw4 : w ^ 4 ≤ 1 / 100000000 := by
    calc w ^ 4 ≤ (1 / 100 : ℝ) ^ 4 := pow_le_pow_left₀ hw0 hw1 4
      _ = 1 / 100000000 := by norm_num
  have hw5 : w ^ 5 ≤ 1 / 10000000000 := by
    calc w ^ 5 ≤ (1 / 100 : ℝ) ^ 5 := pow_le_pow_left₀ hw0 hw1 5
      _ = 1 / 10000000000 := by norm_num
  have hw6 : w ^ 6 ≤ 1 / 1000000000000 := by
    calc w ^ 6 ≤ (1 / 100 : ℝ) ^ 6 := pow_le_pow_left₀ hw0 hw1 6
      _ = 1 / 1000000000000 := by norm_num
  have hw7 : w ^ 7 ≤ 1 / 100000000000000 := by
    calc w ^ 7 ≤ (1 / 100 : ℝ) ^ 7 := pow_le_pow_left₀ hw0 hw1 7
      _ = 1 / 100000000000000 := by norm_num
  have hw8 : w ^ 8 ≤ 1 / 10000000000000000 := by
    calc w ^ 8 ≤ (1 / 100 : ℝ) ^ 8 := pow_le_pow_left₀ hw0 hw1 8
      _ = 1 / 10000000000000000 := by norm_num
  have h1p : 0 ≤ 1 + z + w / 5 := by linarith
  have h1m : 0 ≤ 1 - z + w / 5 := by linarith
  set P := Real.sqrt (1 + z + w / 5) + Real.sqrt (1 - z + w / 5)
  set t := -(3 / 5 : ℝ) * w + (1 / 25 : ℝ) * w ^ 2
  have ht_eq : t = -(3 / 5 : ℝ) * w + (1 / 25 : ℝ) * w ^ 2 := rfl
  have hP_sq : P ^ 2 = 2 + (2 / 5 : ℝ) * w + 2 * Real.sqrt (1 + t) := by
    dsimp [P, t]
    have hprod : Real.sqrt (1 + z + w / 5) * Real.sqrt (1 - z + w / 5) =
        Real.sqrt (1 + (-(3 / 5 : ℝ) * w + (1 / 25 : ℝ) * w ^ 2)) := by
      rw [← Real.sqrt_mul h1p]
      congr 1; dsimp [w]; ring
    have h1 := Real.sq_sqrt h1p
    have h2 := Real.sq_sqrt h1m
    linarith [show (Real.sqrt (1 + z + w / 5) + Real.sqrt (1 - z + w / 5)) ^ 2 =
      Real.sqrt (1 + z + w / 5) ^ 2 + Real.sqrt (1 - z + w / 5) ^ 2 +
      2 * (Real.sqrt (1 + z + w / 5) * Real.sqrt (1 - z + w / 5)) by ring]
  have hw2_le_w : w ^ 2 ≤ w := by
    have : w * w ≤ 1 * w := mul_le_mul_of_nonneg_right (by linarith) hw0
    linarith [sq w]
  have ht_le_35w : |t| ≤ (3 / 5 : ℝ) * w := by
    rw [ht_eq, abs_le]
    constructor <;> linarith [sq_nonneg w, hw2_le_w]
  have ht_abs : |t| ≤ 1 / 4 := by linarith
  have hT8_err : |Real.sqrt (1 + t) - T8 t| ≤ (3 / 10000 : ℝ) * w ^ 9 := by
    have h := sqrt_one_add_approx8 ht_abs
    have hpow : |t| ^ 9 ≤ ((3 / 5 : ℝ) * w) ^ 9 :=
      pow_le_pow_left₀ (abs_nonneg t) ht_le_35w 9
    have h35 : (1 / 50 : ℝ) * (3 / 5 : ℝ) ^ 9 ≤ 3 / 10000 := by norm_num
    have hw9 : 0 ≤ w ^ 9 := pow_nonneg hw0 9
    calc |Real.sqrt (1 + t) - T8 t|
        ≤ (1 / 50 : ℝ) * |t| ^ 9 := h
      _ ≤ (1 / 50 : ℝ) * ((3 / 5 : ℝ) * w) ^ 9 :=
            mul_le_mul_of_nonneg_left hpow (by norm_num)
      _ = ((1 / 50 : ℝ) * (3 / 5 : ℝ) ^ 9) * w ^ 9 := by ring
      _ ≤ (3 / 10000 : ℝ) * w ^ 9 := mul_le_mul_of_nonneg_right h35 hw9
  have hpoly_diff : |Qpair8 w ^ 2 - (2 + (2 / 5 : ℝ) * w + 2 * T8 t)| ≤ (2 / 10000 : ℝ) * w ^ 9 := by
    have hfac : Qpair8 w ^ 2 - (2 + (2 / 5 : ℝ) * w + 2 * T8 t) =
        w ^ 9 * (
          -(127271686081 / 838860800000000 : ℝ)
          + (652297812333 / 13421772800000000 : ℝ) * w
          - (15785921283571 / 2684354560000000000 : ℝ) * w ^ 2
          + (360118442214231 / 429496729600000000000 : ℝ) * w ^ 3
          + (844491983295147 / 17179869184000000000000 : ℝ) * w ^ 4
          + (7153876797696009 / 274877906944000000000000 : ℝ) * w ^ 5
          + (1919393172133250969 / 274877906944000000000000000 : ℝ) * w ^ 6
          + (264619238162190471817 / 175921860444160000000000000000 : ℝ) * w ^ 7
        ) := by
      unfold Qpair8 T8
      dsimp [t]
      ring
    rw [hfac, abs_mul, abs_of_nonneg (pow_nonneg hw0 9)]
    have hinner : |-(127271686081 / 838860800000000 : ℝ)
          + (652297812333 / 13421772800000000 : ℝ) * w
          - (15785921283571 / 2684354560000000000 : ℝ) * w ^ 2
          + (360118442214231 / 429496729600000000000 : ℝ) * w ^ 3
          + (844491983295147 / 17179869184000000000000 : ℝ) * w ^ 4
          + (7153876797696009 / 274877906944000000000000 : ℝ) * w ^ 5
          + (1919393172133250969 / 274877906944000000000000000 : ℝ) * w ^ 6
          + (264619238162190471817 / 175921860444160000000000000000 : ℝ) * w ^ 7| ≤ 2 / 10000 := by
      rw [abs_le]
      have hp2 : 0 ≤ w ^ 2 := pow_nonneg hw0 2
      have hp3 : 0 ≤ w ^ 3 := pow_nonneg hw0 3
      have hp4 : 0 ≤ w ^ 4 := pow_nonneg hw0 4
      have hp5 : 0 ≤ w ^ 5 := pow_nonneg hw0 5
      have hp6 : 0 ≤ w ^ 6 := pow_nonneg hw0 6
      have hp7 : 0 ≤ w ^ 7 := pow_nonneg hw0 7
      constructor <;> linarith
    have := mul_le_mul_of_nonneg_left hinner (pow_nonneg hw0 9)
    linarith
  have hQ_lo : (3 / 2 : ℝ) ≤ Qpair8 w := by
    unfold Qpair8
    linarith [pow_nonneg hw0 2, pow_nonneg hw0 3, pow_nonneg hw0 4,
              pow_nonneg hw0 5, pow_nonneg hw0 6, pow_nonneg hw0 7, pow_nonneg hw0 8]
  have hP_lo : (3 / 2 : ℝ) ≤ P := by
    dsimp [P]
    have h1 : (3 / 4 : ℝ) ≤ Real.sqrt (1 + z + w / 5) := by
      rw [Real.le_sqrt (by norm_num) h1p]; linarith
    have h2 : (3 / 4 : ℝ) ≤ Real.sqrt (1 - z + w / 5) := by
      rw [Real.le_sqrt (by norm_num) h1m]; linarith
    linarith
  have hsum_lo : (3 : ℝ) ≤ P + Qpair8 w := by linarith
  have hsq_err : |P ^ 2 - Qpair8 w ^ 2| ≤ (8 / 10000 : ℝ) * w ^ 9 := by
    have h1 : P ^ 2 - Qpair8 w ^ 2 =
        2 * (Real.sqrt (1 + t) - T8 t) - (Qpair8 w ^ 2 - (2 + (2 / 5 : ℝ) * w + 2 * T8 t)) := by
      rw [hP_sq]; ring
    rw [h1]
    have htri := abs_sub (2 * (Real.sqrt (1 + t) - T8 t))
      (Qpair8 w ^ 2 - (2 + (2 / 5 : ℝ) * w + 2 * T8 t))
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at htri
    linarith
  have hmul : |P - Qpair8 w| * (P + Qpair8 w) = |P ^ 2 - Qpair8 w ^ 2| := by
    rw [← abs_of_nonneg (by linarith : 0 ≤ P + Qpair8 w), ← abs_mul]
    congr 1; ring
  have h3mul : 3 * |P - Qpair8 w| ≤ |P - Qpair8 w| * (P + Qpair8 w) := by
    have := mul_le_mul_of_nonneg_left hsum_lo (abs_nonneg (P - Qpair8 w))
    linarith
  linarith [pow_nonneg hw0 9]

private lemma k4_A1_eq : (k4A1 : ℝ) = (k4W : ℝ) * k4w1 := by unfold k4A1 k4W k4w1; norm_num
private lemma k4_A2_eq : (k4A2 : ℝ) = (k4W : ℝ) * (-k4w2) := by unfold k4A2 k4W k4w2; norm_num
private lemma k4_A3_eq : (k4A3 : ℝ) = (k4W : ℝ) * k4w3 := by unfold k4A3 k4W k4w3; norm_num
private lemma k4_A4_eq : (k4A4 : ℝ) = (k4W : ℝ) * (-k4w4) := by unfold k4A4 k4W k4w4; norm_num
private lemma k4_A5_eq : (k4A5 : ℝ) = (k4W : ℝ) * k4w5 := by unfold k4A5 k4W k4w5; norm_num
private lemma k4_A6_eq : (k4A6 : ℝ) = (k4W : ℝ) * k4w6 := by unfold k4A6 k4W k4w6; norm_num

private lemma k4_q1_eq : (k4q1 : ℝ) = (55 : ℝ) * (k4A1 : ℝ) ^ 2 := by unfold k4q1 k4A1; norm_num
private lemma k4_q2_eq : (k4q2 : ℝ) = (35 : ℝ) * (k4A2 : ℝ) ^ 2 := by unfold k4q2 k4A2; norm_num
private lemma k4_q3_eq : (k4q3 : ℝ) = (5 / 2 : ℝ) * (k4A3 : ℝ) ^ 2 := by unfold k4q3 k4A3; norm_num
private lemma k4_q4_eq : (k4q4 : ℝ) = (1950401 / 2020788 : ℝ) * 10 * (k4A4 : ℝ) ^ 2 := by unfold k4q4 k4A4; norm_num
private lemma k4_q5_eq : (k4q5 : ℝ) = (2304476651 / 461974842 : ℝ) * 10 * (k4A5 : ℝ) ^ 2 := by unfold k4q5 k4A5; norm_num
private lemma k4_q6_eq : (k4q6 : ℝ) = (182532769 / 629250678 : ℝ) * 10 * (k4A6 : ℝ) ^ 2 := by unfold k4q6 k4A6; norm_num

set_option maxHeartbeats 800000 in
/-- **Theorem (Explicit Compact Quadratic Family for `k = 4` Beating Qian & Wang 2006).**
    For every `m ≥ 10^6`, our compact `u = 5` quadratic family satisfies
    `0 < diff4 a1 a2 a3 a4 b1 b2 b3 b4 ≤ 10^120 / m^15`. -/
theorem k4_upper_bound_family {m : ℕ} (hm : 1000000 ≤ m) :
    let a1 := k4A1 ^ 2 * m ^ 2 - k4q1
    let a2 := k4A3 ^ 2 * m ^ 2 + k4q3
    let a3 := k4A5 ^ 2 * m ^ 2 - k4q5
    let a4 := k4A6 ^ 2 * m ^ 2 - k4q6
    let b1 := k4A2 ^ 2 * m ^ 2 - k4q2
    let b2 := k4A4 ^ 2 * m ^ 2 - k4q4
    let b3 := k4W ^ 2 * (m ^ 2 + 10 * m + 20)
    let b4 := k4W ^ 2 * (m ^ 2 - 10 * m + 20)
    1 ≤ a1 ∧ a1 ≤ 10 ^ 220 * m ^ 2 ∧
    1 ≤ a2 ∧ a2 ≤ 10 ^ 220 * m ^ 2 ∧
    1 ≤ a3 ∧ a3 ≤ 10 ^ 220 * m ^ 2 ∧
    1 ≤ a4 ∧ a4 ≤ 10 ^ 220 * m ^ 2 ∧
    1 ≤ b1 ∧ b1 ≤ 10 ^ 220 * m ^ 2 ∧
    1 ≤ b2 ∧ b2 ≤ 10 ^ 220 * m ^ 2 ∧
    1 ≤ b3 ∧ b3 ≤ 10 ^ 220 * m ^ 2 ∧
    1 ≤ b4 ∧ b4 ≤ 10 ^ 220 * m ^ 2 ∧
    0 < diff4 a1 a2 a3 a4 b1 b2 b3 b4 ∧
    diff4 a1 a2 a3 a4 b1 b2 b3 b4 ≤ (10 ^ 120 : ℝ) / (m : ℝ) ^ 15 := by
  intro a1 a2 a3 a4 b1 b2 b3 b4
  have hm_r : (1000000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm2 : 10 ^ 12 ≤ m ^ 2 := by nlinarith only [hm]
  have h10m : 10 * m ≤ m ^ 2 := by nlinarith only [hm]
  -- Bounds `q_i ≤ 100 * A_i^2` and `A_i^2 ≤ 10^219`
  have hq1_le : k4q1 ≤ 60 * k4A1 ^ 2 := by unfold k4q1 k4A1; norm_num
  have hq2_le : k4q2 ≤ 60 * k4A2 ^ 2 := by unfold k4q2 k4A2; norm_num
  have hq3_le : k4q3 ≤ 60 * k4A3 ^ 2 := by unfold k4q3 k4A3; norm_num
  have hq4_le : k4q4 ≤ 60 * k4A4 ^ 2 := by unfold k4q4 k4A4; norm_num
  have hq5_le : k4q5 ≤ 60 * k4A5 ^ 2 := by unfold k4q5 k4A5; norm_num
  have hq6_le : k4q6 ≤ 60 * k4A6 ^ 2 := by unfold k4q6 k4A6; norm_num
  have hA1_pos : 1 ≤ k4A1 ^ 2 := by unfold k4A1; norm_num
  have hA2_pos : 1 ≤ k4A2 ^ 2 := by unfold k4A2; norm_num
  have hA3_pos : 1 ≤ k4A3 ^ 2 := by unfold k4A3; norm_num
  have hA4_pos : 1 ≤ k4A4 ^ 2 := by unfold k4A4; norm_num
  have hA5_pos : 1 ≤ k4A5 ^ 2 := by unfold k4A5; norm_num
  have hA6_pos : 1 ≤ k4A6 ^ 2 := by unfold k4A6; norm_num
  have hW_pos : 1 ≤ k4W ^ 2 := by unfold k4W; norm_num
  have hA1_hi : k4A1 ^ 2 ≤ 10 ^ 219 := by unfold k4A1; norm_num
  have hA2_hi : k4A2 ^ 2 ≤ 10 ^ 219 := by unfold k4A2; norm_num
  have hA3_hi : k4A3 ^ 2 ≤ 10 ^ 219 := by unfold k4A3; norm_num
  have hA4_hi : k4A4 ^ 2 ≤ 10 ^ 219 := by unfold k4A4; norm_num
  have hA5_hi : k4A5 ^ 2 ≤ 10 ^ 219 := by unfold k4A5; norm_num
  have hA6_hi : k4A6 ^ 2 ≤ 10 ^ 219 := by unfold k4A6; norm_num
  have hW_hi : k4W ^ 2 ≤ 10 ^ 219 := by unfold k4W; norm_num
  have h61 : 61 ≤ m ^ 2 := le_trans (by norm_num) hm2
  have hsub_gen : ∀ {A q : ℕ}, q ≤ 60 * A ^ 2 → 1 ≤ A ^ 2 → q + 1 ≤ A ^ 2 * m ^ 2 := fun {A q} hq hA => by
    calc q + 1 ≤ 60 * A ^ 2 + A ^ 2 := Nat.add_le_add hq hA
      _ = A ^ 2 * 61 := by ring
      _ ≤ A ^ 2 * m ^ 2 := Nat.mul_le_mul_left _ h61
  have hhi_sub : ∀ {A q : ℕ}, A ^ 2 ≤ 10 ^ 219 → A ^ 2 * m ^ 2 - q ≤ 10 ^ 220 * m ^ 2 := fun {A q} hA => by
    calc A ^ 2 * m ^ 2 - q ≤ A ^ 2 * m ^ 2 := Nat.sub_le _ _
      _ ≤ 10 ^ 219 * m ^ 2 := Nat.mul_le_mul_right _ hA
      _ ≤ 10 ^ 220 * m ^ 2 := Nat.mul_le_mul_right _ (by norm_num)
  have hsub1 : k4q1 ≤ k4A1 ^ 2 * m ^ 2 := le_trans (Nat.le_succ _) (hsub_gen hq1_le hA1_pos)
  have hsub2 : k4q2 ≤ k4A2 ^ 2 * m ^ 2 := le_trans (Nat.le_succ _) (hsub_gen hq2_le hA2_pos)
  have hsub4 : k4q4 ≤ k4A4 ^ 2 * m ^ 2 := le_trans (Nat.le_succ _) (hsub_gen hq4_le hA4_pos)
  have hsub5 : k4q5 ≤ k4A5 ^ 2 * m ^ 2 := le_trans (Nat.le_succ _) (hsub_gen hq5_le hA5_pos)
  have hsub6 : k4q6 ≤ k4A6 ^ 2 * m ^ 2 := le_trans (Nat.le_succ _) (hsub_gen hq6_le hA6_pos)
  have ha1_lo : 1 ≤ a1 := Nat.le_sub_of_add_le' (hsub_gen hq1_le hA1_pos)
  have ha2_lo : 1 ≤ a2 := le_trans (Nat.le_mul_of_pos_right _ (by omega)) (Nat.le_add_right _ _) |>.trans' hA3_pos
  have ha3_lo : 1 ≤ a3 := Nat.le_sub_of_add_le' (hsub_gen hq5_le hA5_pos)
  have ha4_lo : 1 ≤ a4 := Nat.le_sub_of_add_le' (hsub_gen hq6_le hA6_pos)
  have hb1_lo : 1 ≤ b1 := Nat.le_sub_of_add_le' (hsub_gen hq2_le hA2_pos)
  have hb2_lo : 1 ≤ b2 := Nat.le_sub_of_add_le' (hsub_gen hq4_le hA4_pos)
  have hb3_lo : 1 ≤ b3 := by
    calc 1 ≤ k4W ^ 2 := hW_pos
      _ = k4W ^ 2 * 1 := (Nat.mul_one _).symm
      _ ≤ k4W ^ 2 * (m ^ 2 + 10 * m + 20) := Nat.mul_le_mul_left _ (by omega)
  have hb4_lo : 1 ≤ b4 := by
    calc 1 ≤ k4W ^ 2 := hW_pos
      _ = k4W ^ 2 * 1 := (Nat.mul_one _).symm
      _ ≤ k4W ^ 2 * (m ^ 2 - 10 * m + 20) := Nat.mul_le_mul_left _ (by omega)
  have ha1_hi : a1 ≤ 10 ^ 220 * m ^ 2 := hhi_sub hA1_hi
  have ha2_hi : a2 ≤ 10 ^ 220 * m ^ 2 := by
    have hq3m : k4q3 ≤ k4A3 ^ 2 * m ^ 2 := le_trans (Nat.le_succ _) (hsub_gen hq3_le hA3_pos)
    calc k4A3 ^ 2 * m ^ 2 + k4q3 ≤ k4A3 ^ 2 * m ^ 2 + k4A3 ^ 2 * m ^ 2 := Nat.add_le_add_left hq3m _
      _ = (2 * k4A3 ^ 2) * m ^ 2 := by ring
      _ ≤ (2 * 10 ^ 219) * m ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hA3_hi)
      _ ≤ 10 ^ 220 * m ^ 2 := Nat.mul_le_mul_right _ (by norm_num)
  have ha3_hi : a3 ≤ 10 ^ 220 * m ^ 2 := hhi_sub hA5_hi
  have ha4_hi : a4 ≤ 10 ^ 220 * m ^ 2 := hhi_sub hA6_hi
  have hb1_hi : b1 ≤ 10 ^ 220 * m ^ 2 := hhi_sub hA2_hi
  have hb2_hi : b2 ≤ 10 ^ 220 * m ^ 2 := hhi_sub hA4_hi
  have hb3_hi : b3 ≤ 10 ^ 220 * m ^ 2 := by
    have hm_tri : m ^ 2 + 10 * m + 20 ≤ 3 * m ^ 2 := by nlinarith only [hm]
    calc k4W ^ 2 * (m ^ 2 + 10 * m + 20) ≤ k4W ^ 2 * (3 * m ^ 2) := Nat.mul_le_mul_left _ hm_tri
      _ = (3 * k4W ^ 2) * m ^ 2 := by ring
      _ ≤ (3 * 10 ^ 219) * m ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hW_hi)
      _ ≤ 10 ^ 220 * m ^ 2 := Nat.mul_le_mul_right _ (by norm_num)
  have hb4_hi : b4 ≤ 10 ^ 220 * m ^ 2 := by
    have hm_tri : m ^ 2 - 10 * m + 20 ≤ 3 * m ^ 2 := by
      have : m ^ 2 - 10 * m ≤ m ^ 2 := Nat.sub_le _ _
      nlinarith only [hm, this]
    calc k4W ^ 2 * (m ^ 2 - 10 * m + 20) ≤ k4W ^ 2 * (3 * m ^ 2) := Nat.mul_le_mul_left _ hm_tri
      _ = (3 * k4W ^ 2) * m ^ 2 := by ring
      _ ≤ (3 * 10 ^ 219) * m ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hW_hi)
      _ ≤ 10 ^ 220 * m ^ 2 := Nat.mul_le_mul_right _ (by norm_num)
  -- Set `z = 10 / m ≤ 10^-5` and `w = z^2 = 100 / m^2 ≤ 10^-10`
  set z : ℝ := 10 / (m : ℝ)
  set w : ℝ := z ^ 2
  have hz0 : 0 ≤ z := by positivity
  have hz_le : z ≤ 1 / 100000 := by dsimp [z]; rw [div_le_iff₀ hm_pos]; linarith
  have hw0 : 0 ≤ w := sq_nonneg z
  have hw_le : w ≤ 1 / 10000000000 := by
    calc w = z ^ 2 := rfl
      _ ≤ (1 / 100000 : ℝ) ^ 2 := pow_le_pow_left₀ hz0 hz_le 2
      _ = 1 / 10000000000 := by norm_num
  have hw_eq : w = 100 / (m : ℝ) ^ 2 := by dsimp [w, z]; ring
  -- Express each square root as `(A_i * m) * sqrt(1 + (t_i/5) * w)`
  have hs_a1 : Real.sqrt a1 = (k4A1 : ℝ) * (m : ℝ) * Real.sqrt (1 + (-(11 / 20 : ℝ) * w)) := by
    have hcast : (a1 : ℝ) = ((k4A1 : ℝ) * (m : ℝ)) ^ 2 * (1 + (-(11 / 20 : ℝ) * w)) := by
      dsimp [a1]; rw [Nat.cast_sub hsub1, hw_eq]; push_cast; rw [k4_q1_eq]; field_simp; ring
    rw [hcast, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hs_a2 : Real.sqrt a2 = (k4A3 : ℝ) * (m : ℝ) * Real.sqrt (1 + ((1 / 40 : ℝ) * w)) := by
    have hcast : (a2 : ℝ) = ((k4A3 : ℝ) * (m : ℝ)) ^ 2 * (1 + ((1 / 40 : ℝ) * w)) := by
      dsimp [a2]; rw [hw_eq]; push_cast; rw [k4_q3_eq]; field_simp; ring
    rw [hcast, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hs_a3 : Real.sqrt a3 = (k4A5 : ℝ) * (m : ℝ) * Real.sqrt (1 + (-(2304476651 / 4619748420 : ℝ) * w)) := by
    have hcast : (a3 : ℝ) = ((k4A5 : ℝ) * (m : ℝ)) ^ 2 * (1 + (-(2304476651 / 4619748420 : ℝ) * w)) := by
      dsimp [a3]; rw [Nat.cast_sub hsub5, hw_eq]; push_cast; rw [k4_q5_eq]; field_simp; ring
    rw [hcast, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hs_a4 : Real.sqrt a4 = (k4A6 : ℝ) * (m : ℝ) * Real.sqrt (1 + (-(182532769 / 6292506780 : ℝ) * w)) := by
    have hcast : (a4 : ℝ) = ((k4A6 : ℝ) * (m : ℝ)) ^ 2 * (1 + (-(182532769 / 6292506780 : ℝ) * w)) := by
      dsimp [a4]; rw [Nat.cast_sub hsub6, hw_eq]; push_cast; rw [k4_q6_eq]; field_simp; ring
    rw [hcast, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hs_b1 : Real.sqrt b1 = (k4A2 : ℝ) * (m : ℝ) * Real.sqrt (1 + (-(7 / 20 : ℝ) * w)) := by
    have hcast : (b1 : ℝ) = ((k4A2 : ℝ) * (m : ℝ)) ^ 2 * (1 + (-(7 / 20 : ℝ) * w)) := by
      dsimp [b1]; rw [Nat.cast_sub hsub2, hw_eq]; push_cast; rw [k4_q2_eq]; field_simp; ring
    rw [hcast, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hs_b2 : Real.sqrt b2 = (k4A4 : ℝ) * (m : ℝ) * Real.sqrt (1 + (-(1950401 / 20207880 : ℝ) * w)) := by
    have hcast : (b2 : ℝ) = ((k4A4 : ℝ) * (m : ℝ)) ^ 2 * (1 + (-(1950401 / 20207880 : ℝ) * w)) := by
      dsimp [b2]; rw [Nat.cast_sub hsub4, hw_eq]; push_cast; rw [k4_q4_eq]; field_simp; ring
    rw [hcast, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hs_b3 : Real.sqrt b3 = (k4W : ℝ) * (m : ℝ) * Real.sqrt (1 + z + z ^ 2 / 5) := by
    have hcast : (b3 : ℝ) = ((k4W : ℝ) * (m : ℝ)) ^ 2 * (1 + z + z ^ 2 / 5) := by
      dsimp [b3, z]; push_cast; field_simp; ring
    rw [hcast, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hs_b4 : Real.sqrt b4 = (k4W : ℝ) * (m : ℝ) * Real.sqrt (1 - z + z ^ 2 / 5) := by
    have hcast : (b4 : ℝ) = ((k4W : ℝ) * (m : ℝ)) ^ 2 * (1 - z + z ^ 2 / 5) := by
      dsimp [b4, z]; rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub h10m]; push_cast; field_simp; ring
    rw [hcast, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  -- Apply `sqrt_one_add_approx8` to all 6 pure terms (each has `|c_i| ≤ 1`, so `|c_i * w| ≤ w ≤ 1/4`!)
  have he_pure : ∀ (c : ℝ), |c| ≤ 1 → |Real.sqrt (1 + c * w) - T8 (c * w)| ≤ (1 / 50 : ℝ) * w ^ 9 := by
    intro c hc
    have hcw : |c * w| ≤ w := by
      rw [abs_mul, abs_of_nonneg hw0]
      simpa [one_mul] using mul_le_mul_of_nonneg_right hc hw0
    have h := sqrt_one_add_approx8 (t := c * w) (by linarith)
    have hpow : |c * w| ^ 9 ≤ w ^ 9 := pow_le_pow_left₀ (abs_nonneg _) hcw 9
    have := mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 1 / 50)
    linarith
  have he1 := he_pure (-(11 / 20 : ℝ)) (by norm_num)
  have he2 := he_pure (-(7 / 20 : ℝ)) (by norm_num)
  have he3 := he_pure (1 / 40 : ℝ) (by norm_num)
  have he4 := he_pure (-(1950401 / 20207880 : ℝ)) (by norm_num)
  have he5 := he_pure (-(2304476651 / 4619748420 : ℝ)) (by norm_num)
  have he6 := he_pure (-(182532769 / 6292506780 : ℝ)) (by norm_num)
  have he_pair : |Real.sqrt (1 + z + z ^ 2 / 5) + Real.sqrt (1 - z + z ^ 2 / 5) - Qpair8 w| ≤
      (1 / 3000 : ℝ) * w ^ 9 :=
    k4_pair_approx hz0 (by linarith)
  -- Normalized inner sum `S_norm = (diff_signed) / (W * m)`
  set S_norm : ℝ :=
    k4w1 * Real.sqrt (1 + (-(11 / 20 : ℝ) * w))
    + k4w2 * Real.sqrt (1 + (-(7 / 20 : ℝ) * w))
    + k4w3 * Real.sqrt (1 + ((1 / 40 : ℝ) * w))
    + k4w4 * Real.sqrt (1 + (-(1950401 / 20207880 : ℝ) * w))
    + k4w5 * Real.sqrt (1 + (-(2304476651 / 4619748420 : ℝ) * w))
    + k4w6 * Real.sqrt (1 + (-(182532769 / 6292506780 : ℝ) * w))
    - (Real.sqrt (1 + z + z ^ 2 / 5) + Real.sqrt (1 - z + z ^ 2 / 5))
  have hS_eq : (Real.sqrt a1 + Real.sqrt a2 + Real.sqrt a3 + Real.sqrt a4) -
      (Real.sqrt b1 + Real.sqrt b2 + Real.sqrt b3 + Real.sqrt b4) = (k4W : ℝ) * (m : ℝ) * S_norm := by
    rw [hs_a1, hs_a2, hs_a3, hs_a4, hs_b1, hs_b2, hs_b3, hs_b4,
        k4_A1_eq, k4_A2_eq, k4_A3_eq, k4_A4_eq, k4_A5_eq, k4_A6_eq]
    dsimp [S_norm]; ring
  have hw1_le : |k4w1| ≤ 3 := by unfold k4w1; norm_num
  have hw2_le : |k4w2| ≤ 3 := by unfold k4w2; norm_num
  have hw3_le : |k4w3| ≤ 3 := by unfold k4w3; norm_num
  have hw4_le : |k4w4| ≤ 3 := by unfold k4w4; norm_num
  have hw5_le : |k4w5| ≤ 3 := by unfold k4w5; norm_num
  have hw6_le : |k4w6| ≤ 3 := by unfold k4w6; norm_num
  set c8 : ℝ := -(161866452303987151320657971 / 8982960457411404238124954419200000 : ℝ)
  have hS_err : |S_norm - c8 * w ^ 8| ≤ (1 / 2 : ℝ) * w ^ 9 := by
    have hsplit : S_norm - c8 * w ^ 8 =
        k4w1 * (Real.sqrt (1 + (-(11 / 20 : ℝ) * w)) - T8 (-(11 / 20 : ℝ) * w))
        + k4w2 * (Real.sqrt (1 + (-(7 / 20 : ℝ) * w)) - T8 (-(7 / 20 : ℝ) * w))
        + k4w3 * (Real.sqrt (1 + ((1 / 40 : ℝ) * w)) - T8 ((1 / 40 : ℝ) * w))
        + k4w4 * (Real.sqrt (1 + (-(1950401 / 20207880 : ℝ) * w)) - T8 (-(1950401 / 20207880 : ℝ) * w))
        + k4w5 * (Real.sqrt (1 + (-(2304476651 / 4619748420 : ℝ) * w)) - T8 (-(2304476651 / 4619748420 : ℝ) * w))
        + k4w6 * (Real.sqrt (1 + (-(182532769 / 6292506780 : ℝ) * w)) - T8 (-(182532769 / 6292506780 : ℝ) * w))
        - (Real.sqrt (1 + z + z ^ 2 / 5) + Real.sqrt (1 - z + z ^ 2 / 5) - Qpair8 w) := by
      dsimp [S_norm, c8]; rw [← k4_exact_moment_cancellation w]; ring
    rw [hsplit]
    have hterm : ∀ (a b : ℝ), |a| ≤ 3 → |b| ≤ (1 / 50 : ℝ) * w ^ 9 → |a * b| ≤ (3 / 50 : ℝ) * w ^ 9 := by
      intro a b ha hb
      rw [abs_mul]
      have h1 := mul_le_mul ha hb (abs_nonneg b) (by norm_num)
      linarith
    have ht1 := abs_le.mp (hterm _ _ hw1_le he1)
    have ht2 := abs_le.mp (hterm _ _ hw2_le he2)
    have ht3 := abs_le.mp (hterm _ _ hw3_le he3)
    have ht4 := abs_le.mp (hterm _ _ hw4_le he4)
    have ht5 := abs_le.mp (hterm _ _ hw5_le he5)
    have ht6 := abs_le.mp (hterm _ _ hw6_le he6)
    have ht7 := abs_le.mp he_pair
    have hw9 : 0 ≤ w ^ 9 := pow_nonneg hw0 9
    rw [abs_le]
    constructor <;> linarith
  -- Since `w ≤ 10^-10`, `(1/2) * w^9 ≤ 5 * 10^-11 * w^8 << |c8| * w^8 ≈ 1.8 * 10^-8 * w^8`!
  have hw8_pos : 0 < w ^ 8 := pow_pos (by dsimp [w, z]; positivity) 8
  have hw9_le : (1 / 2 : ℝ) * w ^ 9 ≤ (1 / 10000000000 : ℝ) * w ^ 8 := by
    have h9 : w ^ 9 = w * w ^ 8 := by ring
    rw [h9]
    have := mul_le_mul_of_nonneg_right hw_le (le_of_lt hw8_pos)
    linarith
  have hc8_hi : c8 ≤ -(1 / 100000000 : ℝ) := by dsimp [c8]; norm_num
  have hc8_lo : -(2 / 100000000 : ℝ) ≤ c8 := by dsimp [c8]; norm_num
  have hS_b := abs_le.mp hS_err
  have hS_neg : S_norm ≤ -(1 / 200000000 : ℝ) * w ^ 8 := by
    nlinarith only [hS_b.2, hc8_hi, hw9_le, hw8_pos]
  have hS_lo : -(3 / 100000000 : ℝ) * w ^ 8 ≤ S_norm := by
    nlinarith only [hS_b.1, hc8_lo, hw9_le, hw8_pos]
  have hW_rpos : (0 : ℝ) < (k4W : ℝ) := by exact_mod_cast (by unfold k4W; norm_num : 0 < k4W)
  have hW_rle : (k4W : ℝ) ≤ (10 ^ 109 : ℝ) := by unfold k4W; norm_num
  have hdiff_eq : diff4 a1 a2 a3 a4 b1 b2 b3 b4 = (k4W : ℝ) * (m : ℝ) * (-S_norm) := by
    dsimp [diff4]
    rw [hS_eq, abs_mul, abs_mul, abs_of_pos hW_rpos, abs_of_pos hm_pos, abs_of_neg (by linarith)]
  have hdiff_pos : 0 < diff4 a1 a2 a3 a4 b1 b2 b3 b4 := by
    rw [hdiff_eq]
    exact mul_pos (mul_pos hW_rpos hm_pos) (by linarith)
  have hdiff_le : diff4 a1 a2 a3 a4 b1 b2 b3 b4 ≤ (10 ^ 120 : ℝ) / (m : ℝ) ^ 15 := by
    rw [hdiff_eq]
    have hw8_m : (m : ℝ) * w ^ 8 = (10 ^ 16 : ℝ) / (m : ℝ) ^ 15 := by
      have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
      rw [hw_eq]; field_simp; ring
    set P109 : ℝ := (10 : ℝ) ^ 109
    set P120 : ℝ := (10 : ℝ) ^ 120
    have hstep1 : (k4W : ℝ) * (m : ℝ) * (-S_norm) ≤
        P109 * ((m : ℝ) * ((3 / 100000000 : ℝ) * w ^ 8)) := by
      have h1 : (m : ℝ) * (-S_norm) ≤ (m : ℝ) * ((3 / 100000000 : ℝ) * w ^ 8) :=
        mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hm_pos)
      have h2 : (k4W : ℝ) * ((m : ℝ) * (-S_norm)) ≤
          P109 * ((m : ℝ) * ((3 / 100000000 : ℝ) * w ^ 8)) :=
        mul_le_mul hW_rle h1 (mul_nonneg (le_of_lt hm_pos) (by linarith)) (pow_nonneg (by norm_num) 109)
      linarith
    have hstep2 : P109 * ((m : ℝ) * ((3 / 100000000 : ℝ) * w ^ 8)) =
        (P109 * (3 / 100000000 : ℝ)) * ((m : ℝ) * w ^ 8) := by ring
    rw [hstep2, hw8_m] at hstep1
    have hconst : P109 * (3 / 100000000 : ℝ) * (10 ^ 16 : ℝ) ≤ P120 := by
      have h1 : P109 * (10 : ℝ) ^ 16 = (10 : ℝ) ^ 5 * P120 := by
        dsimp [P109, P120]
        rw [← pow_add, ← pow_add]
      have heq : P109 * (3 / 100000000 : ℝ) * (10 ^ 16 : ℝ) =
          (3 / 1000 : ℝ) * P120 := by
        calc P109 * (3 / 100000000 : ℝ) * (10 ^ 16 : ℝ)
            = (3 / 100000000 : ℝ) * (P109 * (10 : ℝ) ^ 16) := by ring
          _ = (3 / 100000000 : ℝ) * ((10 : ℝ) ^ 5 * P120) := by rw [h1]
          _ = ((3 / 100000000 : ℝ) * (10 : ℝ) ^ 5) * P120 := by ring
          _ = (3 / 1000 : ℝ) * P120 := by norm_num
      rw [heq]
      have hP120 : 0 ≤ P120 := pow_nonneg (by norm_num) 120
      linarith only [hP120]
    have hm15_pos : (0 : ℝ) < (m : ℝ) ^ 15 := pow_pos hm_pos 15
    have hstep3 : (P109 * (3 / 100000000 : ℝ)) * ((10 ^ 16 : ℝ) / (m : ℝ) ^ 15) ≤
        P120 / (m : ℝ) ^ 15 := by
      rw [show (P109 * (3 / 100000000 : ℝ)) * ((10 ^ 16 : ℝ) / (m : ℝ) ^ 15) =
          (P109 * (3 / 100000000 : ℝ) * (10 ^ 16 : ℝ)) / (m : ℝ) ^ 15 by ring]
      exact div_le_div_of_nonneg_right hconst (le_of_lt hm15_pos)
    exact le_trans hstep1 hstep3
  exact ⟨ha1_lo, ha1_hi, ha2_lo, ha2_hi, ha3_lo, ha3_hi, ha4_lo, ha4_hi,
         hb1_lo, hb1_hi, hb2_lo, hb2_hi, hb3_lo, hb3_hi, hb4_lo, hb4_hi,
         hdiff_pos, hdiff_le⟩

/-- **Theorem (Global Upper Bound for `k = 4`: $r(n, 4) = O(n^{-15/2})$).**
    Beats Qian & Wang (*IPL* 2006), $r(n, 4) = O(n^{-13/2})$, by a full factor of $n$.
    For every integer $n \ge 10^{232}$, there exist $1 \le a_1, \dots, b_4 \le n$
    with $0 < \mathrm{diff4}(a_1, a_2, a_3, a_4, b_1, b_2, b_3, b_4) \le \dfrac{10^{1780}}{n^7 \sqrt{n}}$. -/
theorem k4_upper_bound {n : ℕ} (hn : 10 ^ 232 ≤ n) :
    ∃ a1 a2 a3 a4 b1 b2 b3 b4 : ℕ,
      1 ≤ a1 ∧ a1 ≤ n ∧ 1 ≤ a2 ∧ a2 ≤ n ∧ 1 ≤ a3 ∧ a3 ≤ n ∧ 1 ≤ a4 ∧ a4 ≤ n ∧
      1 ≤ b1 ∧ b1 ≤ n ∧ 1 ≤ b2 ∧ b2 ≤ n ∧ 1 ≤ b3 ∧ b3 ≤ n ∧ 1 ≤ b4 ∧ b4 ≤ n ∧
      0 < diff4 a1 a2 a3 a4 b1 b2 b3 b4 ∧
      diff4 a1 a2 a3 a4 b1 b2 b3 b4 ≤ (10 ^ 1780 : ℝ) / ((n : ℝ) ^ 7 * Real.sqrt n) := by
  set M : ℕ := 10 ^ 220
  set m := Nat.sqrt (n / M)
  have hm_ge : 1000000 ≤ m := by
    dsimp [m, M]
    rw [Nat.le_sqrt]
    have hdiv : 10 ^ 12 ≤ n / 10 ^ 220 := by
      rw [Nat.le_div_iff_mul_le (pow_pos (by norm_num) 220)]
      calc 10 ^ 12 * 10 ^ 220 = 10 ^ 232 := by rw [← pow_add]
        _ ≤ n := hn
    calc 1000000 * 1000000 = 10 ^ 12 := by norm_num
      _ ≤ n / 10 ^ 220 := hdiv
  have hMm2_le : M * m ^ 2 ≤ n := by
    have hm2 : m * m ≤ n / M := Nat.sqrt_le (n / M)
    have hsq : m ^ 2 = m * m := sq m
    rw [hsq]
    have hMpos : 0 < M := pow_pos (by norm_num) 220
    have h := (Nat.le_div_iff_mul_le hMpos).mp hm2
    simpa only [mul_comm] using h
  have hMm1_gt : n < M * (m + 1) ^ 2 := by
    have hm1 : n / M + 1 ≤ (m + 1) * (m + 1) := Nat.succ_le_of_lt (Nat.lt_succ_sqrt (n / M))
    have hsq : (m + 1) ^ 2 = (m + 1) * (m + 1) := sq (m + 1)
    rw [hsq]
    have hMpos : 0 < M := pow_pos (by norm_num) 220
    have hmod := Nat.div_add_mod n M
    have hlt := Nat.mod_lt n hMpos
    calc n = M * (n / M) + n % M := hmod.symm
      _ < M * (n / M) + M := Nat.add_lt_add_left hlt _
      _ = M * (n / M + 1) := by ring
      _ ≤ M * ((m + 1) * (m + 1)) := Nat.mul_le_mul_left M hm1
  have hf := k4_upper_bound_family hm_ge
  refine ⟨k4A1 ^ 2 * m ^ 2 - k4q1, k4A3 ^ 2 * m ^ 2 + k4q3,
    k4A5 ^ 2 * m ^ 2 - k4q5, k4A6 ^ 2 * m ^ 2 - k4q6,
    k4A2 ^ 2 * m ^ 2 - k4q2, k4A4 ^ 2 * m ^ 2 - k4q4,
    k4W ^ 2 * (m ^ 2 + 10 * m + 20), k4W ^ 2 * (m ^ 2 - 10 * m + 20),
    hf.1, le_trans hf.2.1 hMm2_le,
    hf.2.2.1, le_trans hf.2.2.2.1 hMm2_le,
    hf.2.2.2.2.1, le_trans hf.2.2.2.2.2.1 hMm2_le,
    hf.2.2.2.2.2.2.1, le_trans hf.2.2.2.2.2.2.2.1 hMm2_le,
    hf.2.2.2.2.2.2.2.2.1, le_trans hf.2.2.2.2.2.2.2.2.2.1 hMm2_le,
    hf.2.2.2.2.2.2.2.2.2.2.1, le_trans hf.2.2.2.2.2.2.2.2.2.2.2.1 hMm2_le,
    hf.2.2.2.2.2.2.2.2.2.2.2.2.1, le_trans hf.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hMm2_le,
    hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, le_trans hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hMm2_le,
    hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ?_⟩
  have hdiff_m := hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := lt_of_lt_of_le (pow_pos (by norm_num) 232) hn
    exact_mod_cast this
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hr_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  obtain ⟨P110, hP110⟩ : ∃ P : ℝ, P = (10 : ℝ) ^ 110 := ⟨_, rfl⟩
  obtain ⟨P120, hP120⟩ : ∃ P : ℝ, P = (10 : ℝ) ^ 120 := ⟨_, rfl⟩
  obtain ⟨P1780, hP1780⟩ : ∃ P : ℝ, P = (10 : ℝ) ^ 1780 := ⟨_, rfl⟩
  have hP110_nn : 0 ≤ P110 := hP110.symm ▸ pow_nonneg (by norm_num) 110
  have hP120_nn : 0 ≤ P120 := hP120.symm ▸ pow_nonneg (by norm_num) 120
  have hn_le_sq : (n : ℝ) ≤ (2 * P110 * (m : ℝ)) ^ 2 := by
    have h1 : (n : ℝ) < (M : ℝ) * ((m : ℝ) + 1) ^ 2 := by exact_mod_cast hMm1_gt
    have hm10 : (1000000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
    have hM_eq : (M : ℝ) = P110 ^ 2 := by
      rw [hP110]
      change ((10 ^ 220 : ℕ) : ℝ) = ((10 : ℝ) ^ 110) ^ 2
      rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
    have h1' : (n : ℝ) ≤ P110 ^ 2 * ((m : ℝ) + 1) ^ 2 := by
      rw [hM_eq] at h1
      exact le_of_lt h1
    have hm_sq : ((m : ℝ) + 1) ^ 2 ≤ (2 * (m : ℝ)) ^ 2 := by
      have h1m : (1 : ℝ) ≤ (m : ℝ) := le_trans (by norm_num) hm10
      have h0 : (0 : ℝ) ≤ (m : ℝ) + 1 := add_nonneg (le_of_lt hm_pos) zero_le_one
      have hle : (m : ℝ) + 1 ≤ 2 * (m : ℝ) := by rw [two_mul]; exact add_le_add le_rfl h1m
      exact pow_le_pow_left₀ h0 hle 2
    calc (n : ℝ) ≤ P110 ^ 2 * ((m : ℝ) + 1) ^ 2 := h1'
      _ ≤ P110 ^ 2 * (2 * (m : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_left hm_sq (sq_nonneg _)
      _ = (2 * P110 * (m : ℝ)) ^ 2 := by ring
  have hr_le : Real.sqrt n ≤ 2 * P110 * (m : ℝ) := by
    rw [Real.sqrt_le_left (mul_nonneg (mul_nonneg (by norm_num) hP110_nn) (le_of_lt hm_pos))]
    exact hn_le_sq
  have hpow15 : (n : ℝ) ^ 7 * Real.sqrt n ≤ (2 * P110 * (m : ℝ)) ^ 15 := by
    have hr15 : (n : ℝ) ^ 7 * Real.sqrt n = (Real.sqrt n) ^ 15 := by
      have hsq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (le_of_lt hn_pos)
      calc (n : ℝ) ^ 7 * Real.sqrt n = (Real.sqrt n ^ 2) ^ 7 * Real.sqrt n := by rw [hsq]
        _ = (Real.sqrt n) ^ 15 := by ring
    rw [hr15]
    exact pow_le_pow_left₀ (le_of_lt hr_pos) hr_le 15
  have hstep : P120 / (m : ℝ) ^ 15 ≤ P1780 / ((n : ℝ) ^ 7 * Real.sqrt n) := by
    rw [div_le_div_iff₀ (pow_pos hm_pos 15) (mul_pos (pow_pos hn_pos 7) hr_pos)]
    have hconst : P120 * (2 * P110) ^ 15 ≤ P1780 := by
      have h215 : (2 : ℝ) ^ 15 ≤ (10 : ℝ) ^ 10 := by norm_num
      have hpow : P120 * P110 ^ 15 = (10 : ℝ) ^ 1770 := by
        rw [hP120, hP110, ← pow_mul, ← pow_add]
      calc P120 * (2 * P110) ^ 15
          = (2 : ℝ) ^ 15 * (P120 * P110 ^ 15) := by ring
        _ = (2 : ℝ) ^ 15 * (10 : ℝ) ^ 1770 := by rw [hpow]
        _ ≤ (10 : ℝ) ^ 10 * (10 : ℝ) ^ 1770 :=
              mul_le_mul_of_nonneg_right h215 (pow_nonneg (by norm_num) 1770)
        _ = P1780 := by rw [hP1780, ← pow_add]
    have hm15 : 0 ≤ (m : ℝ) ^ 15 := pow_nonneg (le_of_lt hm_pos) 15
    calc P120 * ((n : ℝ) ^ 7 * Real.sqrt n)
        ≤ P120 * (2 * P110 * (m : ℝ)) ^ 15 :=
          mul_le_mul_of_nonneg_left hpow15 hP120_nn
      _ = (P120 * (2 * P110) ^ 15) * (m : ℝ) ^ 15 := by ring
      _ ≤ P1780 * (m : ℝ) ^ 15 := mul_le_mul_of_nonneg_right hconst hm15
  rw [← hP120] at hdiff_m
  rw [← hP1780]
  exact le_trans hdiff_m hstep

end SumOfSquareRoots
