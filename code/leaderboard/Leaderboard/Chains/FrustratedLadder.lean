/-
Copyright (c) 2026 CertifiedGaps contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CertifiedGaps contributors
-/
import CertifiedGaps.ChainCheck

/-!
# Chain certificates: `Leaderboard.Records.FrustratedLadder`

Generated from the seed defects of `data/models/frustrated_ladder/certificate_*.json`. Each `x`
is the 14-step chain of `Leaderboard.Records.FrustratedLadder.x`, and `x_valid` checks it in
the kernel.
-/

namespace Leaderboard.Chains.FrustratedLadder

open CertifiedGaps

/-- Chain certificate of `Leaderboard.Records.FrustratedLadder.Jx_1_4_Jperp_3`
(Jx = 1/4, Jperp = 3, seed (4, 5/2)). -/
def Jx_1_4_Jperp_3 : ChainCertificate where
  s := [41542354e-9, 84795785e-10, 22180496e-11, 11271319e-14, 25845808e-21, 13363973e-34,
      35719158e-61, 25517165e-114, 13022515e-220, 3391718e-432, 23007502e-858, 10586903e-1708,
      22416504e-3409, 10049994e-6810, 20200476e-13613]
  t := [36862387e-9, 3804585e-9, 31018586e-12, 1931484e-15, 74613608e-25, 11134381e-41,
      24794889e-75, 12295731e-142, 30237001e-277, 18285525e-546, 66872085e-1085, 89437516e-2162,
      15998139e-4315, 51188091e-8623, 52404414e-17238]
  r := 67667952e-7
  ε := 20200476e-13613

/-- Kernel check of `Jx_1_4_Jperp_3`. -/
theorem Jx_1_4_Jperp_3_valid : Jx_1_4_Jperp_3.Valid := by decide +kernel

/-- Chain certificate of `Leaderboard.Records.FrustratedLadder.Jx_1_4_Jperp_5_2`
(Jx = 1/4, Jperp = 5/2, seed (4, 3)). -/
def Jx_1_4_Jperp_5_2 : ChainCertificate where
  s := [8731401e-8, 31529729e-9, 27453202e-10, 1608122e-11, 51899012e-17, 53870772e-26,
      58041202e-44, 67375623e-80, 90789492e-152, 16485464e-295, 54354105e-583, 59087375e-1158,
      69826358e-2308, 97514406e-4608, 19018119e-9207]
  t := [40467901e-9, 73796859e-10, 15696973e-11, 5448298e-14, 59934782e-22, 7185002e-35,
      10324851e-63, 2132051e-118, 9091283e-230, 16530286e-453, 54650072e-899, 59732608e-1790,
      7135969e-3571, 10184411e-7135, 20744446e-14263]
  r := 36430382e-7
  ε := 19018119e-9207

/-- Kernel check of `Jx_1_4_Jperp_5_2`. -/
theorem Jx_1_4_Jperp_5_2_valid : Jx_1_4_Jperp_5_2.Valid := by decide +kernel

/-- Chain certificate of `Leaderboard.Records.FrustratedLadder.Jx_1_2_Jperp_3`
(Jx = 1/2, Jperp = 3, seed (4, 3)). -/
def Jx_1_2_Jperp_3 : ChainCertificate where
  s := [12550937e-9, 56573686e-11, 80160214e-14, 13433552e-19, 36161402e-31, 26153037e-54,
      13679627e-100, 37426439e-193, 28014767e-378, 15696544e-748, 49276299e-1489, 48563073e-2970,
      47167442e-5932, 44495352e-11856, 39596727e-23704]
  t := [77927707e-10, 13357328e-11, 35912513e-15, 2579514e-21, 13307785e-36, 35419429e-65,
      2509072e-121, 12590885e-236, 31706078e-465, 20105508e-922, 80846291e-1837, 13072246e-3665,
      34176724e-7323, 2336097e-14637, 10914699e-29268]
  r := 27942866e-6
  ε := 39596727e-23704

/-- Kernel check of `Jx_1_2_Jperp_3`. -/
theorem Jx_1_2_Jperp_3_valid : Jx_1_2_Jperp_3.Valid := by decide +kernel

/-- Chain certificate of `Leaderboard.Records.FrustratedLadder.Jx_1_2_Jperp_5_2`
(Jx = 1/2, Jperp = 5/2, seed (4, 13/4)). -/
def Jx_1_2_Jperp_5_2 : ChainCertificate where
  s := [27041455e-9, 29265519e-10, 22769034e-12, 1108e-12, 24657856e-25, 12160417e-42, 29575149e-77,
      17493789e-146, 61206531e-285, 74924789e-562, 11227449e-1115, 25211123e-2223, 12712015e-4438,
      32319066e-8869, 20890441e-17730]
  t := [18715268e-9, 86346457e-11, 15347124e-13, 47141076e-19, 44445645e-30, 39508308e-52,
      31218129e-96, 19491432e-184, 75983185e-361, 11546889e-713, 2666613e-1418, 1422165e-2829,
      40451066e-5653, 32725775e-11298, 21419527e-22588]
  r := 12068794e-6
  ε := 20890441e-17730

/-- Kernel check of `Jx_1_2_Jperp_5_2`. -/
theorem Jx_1_2_Jperp_5_2_valid : Jx_1_2_Jperp_5_2.Valid := by decide +kernel

/-- Chain certificate of `Leaderboard.Records.FrustratedLadder.Jx_1_2_Jperp_2`
(Jx = 1/2, Jperp = 2, seed (4, 15/4)). -/
def Jx_1_2_Jperp_2 : ChainCertificate where
  s := [74233037e-9, 22150213e-9, 13076902e-10, 36104293e-13, 26138055e-18, 1366405e-27,
      37341253e-49, 27887384e-90, 15554124e-172, 48386155e-337, 468244e-664, 43850489e-1324,
      38457308e-2640, 29579291e-5272, 1749869e-10535]
  t := [36081705e-9, 50647446e-10, 66467391e-12, 93241747e-16, 17436825e-23, 6080905e-38,
      73954812e-70, 10938629e-131, 23930721e-255, 11453589e-502, 26236941e-997, 13767542e-1986,
      37909043e-3965, 28741911e-7922, 16521949e-15836]
  r := 43911843e-7
  ε := 1749869e-10535

/-- Kernel check of `Jx_1_2_Jperp_2`. -/
theorem Jx_1_2_Jperp_2_valid : Jx_1_2_Jperp_2.Valid := by decide +kernel

/-- Chain certificate of `Leaderboard.Records.FrustratedLadder.Jx_1_2_Jperp_7_4`
(Jx = 1/2, Jperp = 7/4, seed (4, 17/4)). -/
def Jx_1_2_Jperp_7_4 : ChainCertificate where
  s := [14217597e-8, 87093239e-9, 24717182e-9, 14305775e-10, 41551668e-13, 34536339e-18,
      23855175e-28, 11381388e-48, 25907199e-89, 1342366e-169, 3603893e-332, 2597609e-657,
      13495146e-1308, 36423794e-2609, 26533856e-5210]
  t := [4120784e-8, 18352197e-9, 20505725e-10, 15414099e-12, 61194793e-17, 79182581e-26,
      1257757e-42, 3163934e-78, 20020957e-150, 80167744e-293, 12853735e-577, 33043701e-1147,
      21837724e-2286, 95377238e-4565, 18193636e-9121]
  r := 20772912e-7
  ε := 26533856e-5210

/-- Kernel check of `Jx_1_2_Jperp_7_4`. -/
theorem Jx_1_2_Jperp_7_4_valid : Jx_1_2_Jperp_7_4.Valid := by decide +kernel

/-- Chain certificate of `Leaderboard.Records.FrustratedLadder.Jx_3_4_Jperp_3`
(Jx = 3/4, Jperp = 3, seed (4, 7/2)). -/
def Jx_3_4_Jperp_3 : ChainCertificate where
  s := [11553079e-10, 72344046e-13, 17883121e-17, 78861486e-27, 12934831e-45, 33512275e-83,
      22461503e-158, 10090383e-308, 20363166e-609, 82931706e-1211, 13755336e-2413, 37841854e-4819,
      28640119e-9630, 16405129e-19252, 53825652e-38497]
  t := [14835196e-10, 44429145e-13, 39481094e-18, 31175136e-28, 19437783e-48, 75565482e-89,
      11420285e-169, 26084582e-331, 13608109e-654, 37036127e-1301, 27433495e-2594, 15051933e-5180,
      45312138e-10353, 41063798e-20698, 33724711e-41388]
  r := 2234374e-4
  ε := 53825652e-38497

/-- Kernel check of `Jx_3_4_Jperp_3`. -/
theorem Jx_3_4_Jperp_3_valid : Jx_3_4_Jperp_3.Valid := by decide +kernel

/-- Chain certificate of `Leaderboard.Records.FrustratedLadder.Jx_3_4_Jperp_5_2`
(Jx = 3/4, Jperp = 5/2, seed (4, 4)). -/
def Jx_3_4_Jperp_5_2 : ChainCertificate where
  s := [29251869e-10, 35494918e-12, 35327458e-16, 27430467e-24, 15176711e-40, 46069808e-73,
      42448545e-138, 3603758e-267, 25974144e-528, 13493124e-1048, 3641288e-2088, 26517957e-4170,
      14064041e-8332, 3955945e-16656, 31299002e-33306]
  t := [25281015e-10, 13061764e-12, 34132503e-17, 23300558e-26, 10858321e-44, 23580627e-81,
      1112092e-153, 24734973e-301, 12236378e-594, 2994579e-1180, 17935007e-2354, 64332896e-4701,
      82774431e-9394, 13703213e-18779, 3755561e-37550]
  r := 10773002e-5
  ε := 31299002e-33306

/-- Kernel check of `Jx_3_4_Jperp_5_2`. -/
theorem Jx_3_4_Jperp_5_2_valid : Jx_3_4_Jperp_5_2.Valid := by decide +kernel

/-- Chain certificate of `Leaderboard.Records.FrustratedLadder.Jx_3_4_Jperp_2`
(Jx = 3/4, Jperp = 2, seed (4, 9/2)). -/
def Jx_3_4_Jperp_2 : ChainCertificate where
  s := [10205554e-9, 4022302e-10, 42690147e-14, 38915397e-20, 3041397e-31, 18500509e-56,
      68453767e-105, 93718365e-202, 17566264e-395, 61714727e-783, 76174151e-1558, 11605003e-3107,
      26935219e-6207, 14510121e-12406, 42108723e-24805]
  t := [74245535e-10, 11895862e-11, 28414111e-15, 16147457e-22, 52148074e-37, 54388433e-66,
      59162033e-124, 70002923e-240, 98008185e-472, 19211209e-935, 73814111e-1863, 10897046e-3717,
      23749123e-7427, 11280417e-14846, 25449562e-29685]
  r := 32618879e-6
  ε := 42108723e-24805

/-- Kernel check of `Jx_3_4_Jperp_2`. -/
theorem Jx_3_4_Jperp_2_valid : Jx_3_4_Jperp_2.Valid := by decide +kernel

/-- Chain certificate of `Leaderboard.Records.FrustratedLadder.Jx_3_4_Jperp_7_4`
(Jx = 3/4, Jperp = 7/4, seed (4, 19/4)). -/
def Jx_3_4_Jperp_7_4 : ChainCertificate where
  s := [25342635e-9, 25066235e-10, 16433754e-12, 57340966e-17, 65987758e-26, 87088726e-44,
      15168893e-79, 46019063e-151, 42355084e-294, 35879063e-580, 25746144e-1152, 13257279e-2296,
      3515109e-4584, 24711983e-9162, 12213643e-18316]
  t := [16926563e-9, 69686418e-11, 99636873e-14, 19866501e-19, 78935599e-31, 12461658e-53,
      31058585e-99, 19292715e-190, 74441771e-373, 11083155e-737, 24567265e-1467, 12071011e-2926,
      29141862e-5845, 16984963e-11682, 57697794e-23357]
  r := 13105231e-6
  ε := 12213643e-18316

/-- Kernel check of `Jx_3_4_Jperp_7_4`. -/
theorem Jx_3_4_Jperp_7_4_valid : Jx_3_4_Jperp_7_4.Valid := by decide +kernel

/-- Chain certificate of `Leaderboard.Records.FrustratedLadder.Jx_3_4_Jperp_3_2`
(Jx = 3/4, Jperp = 3/2, seed (4, 11/2)). -/
def Jx_3_4_Jperp_3_2 : ChainCertificate where
  s := [12360377e-8, 57915681e-9, 9193629e-9, 17989732e-11, 64881201e-15, 8419177e-21, 14176509e-35,
      40194682e-63, 3231225e-117, 20881631e-228, 87208503e-449, 15210646e-889, 46272751e-1771,
      4282335e-3533, 36676787e-7060]
  t := [28631539e-9, 78091671e-10, 31824568e-11, 33361347e-14, 26799145e-20, 14818682e-32,
      43960693e-57, 38650886e-106, 2987782e-203, 17853683e-400, 637508e-791, 81283291e-1578,
      13213947e-3147, 3492168e-6286, 24390475e-12566]
  r := 26940388e-7
  ε := 36676787e-7060

/-- Kernel check of `Jx_3_4_Jperp_3_2`. -/
theorem Jx_3_4_Jperp_3_2_valid : Jx_3_4_Jperp_3_2.Valid := by decide +kernel

/-- Chain certificate of `Leaderboard.Records.FrustratedLadder.Jx_1_Jperp_3`
(Jx = 1, Jperp = 3, seed (4, 27/4)). -/
def Jx_1_Jperp_3 : ChainCertificate where
  s := [6095192e-15, 64549881e-22, 56068139e-35, 19368475e-61, 14086697e-114, 52122716e-221,
      5792096e-433, 67362398e-860, 90755268e-1712, 16473038e-3415, 54272197e-6823, 58909428e-13638,
      69406415e-27268, 96345009e-54528, 18564722e-109047]
  t := [10143168e-14, 20576779e-21, 84680767e-35, 14341665e-61, 41136671e-115, 33844515e-222,
      22909024e-436, 10496468e-864, 22035169e-1721, 97109735e-3435, 18860602e-6861, 71144462e-13715,
      10123069e-27421, 20495306e-54835, 84011514e-109663]
  r := 99999999e-2
  ε := 18564722e-109047

/-- Kernel check of `Jx_1_Jperp_3`. -/
theorem Jx_1_Jperp_3_valid : Jx_1_Jperp_3.Valid := by decide +kernel

/-- Chain certificate of `Leaderboard.Records.FrustratedLadder.Jx_1_Jperp_5_2`
(Jx = 1, Jperp = 5/2, seed (4, 8)). -/
def Jx_1_Jperp_5_2 : ChainCertificate where
  s := [6161614e-15, 93135324e-22, 12230162e-34, 94484167e-61, 34124633e-113, 30966304e-218,
      20554196e-428, 84887331e-849, 14412027e-1689, 41541305e-3371, 34513601e-6734, 23823774e-13460,
      11351445e-26912, 25771061e-53817, 13282952e-107626]
  t := [12415776e-14, 30830313e-21, 19010164e-34, 72277268e-61, 10448007e-113, 21832171e-219,
      95328739e-431, 18175137e-853, 66067121e-1699, 8729729e-3389, 15241634e-6771, 46461482e-13535,
      43173387e-27062, 37278827e-54116, 27794219e-108224]
  r := 99999999e-2
  ε := 13282952e-107626

/-- Kernel check of `Jx_1_Jperp_5_2`. -/
theorem Jx_1_Jperp_5_2_valid : Jx_1_Jperp_5_2.Valid := by decide +kernel

/-- Chain certificate of `Leaderboard.Records.FrustratedLadder.Jx_1_Jperp_2`
(Jx = 1, Jperp = 2, seed (4, 41/4)). -/
def Jx_1_Jperp_2 : ChainCertificate where
  s := [8788917e-15, 75293086e-22, 69064319e-35, 27818017e-61, 27933271e-114, 19951468e-220,
      83924534e-433, 14124861e-857, 39902632e-1707, 31844401e-3406, 20281318e-6804, 82266372e-13601,
      13535512e-27193, 36642018e-54379, 2685275e-108749]
  t := [10513571e-14, 22107044e-21, 97744279e-35, 19107889e-61, 73022285e-115, 10664509e-221,
      22746351e-435, 1034793e-861, 21415932e-1717, 91728429e-3427, 1682821e-6844, 56637731e-13683,
      64156652e-27358, 8232152e-54707, 13553666e-109407]
  r := 99999999e-2
  ε := 2685275e-108749

/-- Kernel check of `Jx_1_Jperp_2`. -/
theorem Jx_1_Jperp_2_valid : Jx_1_Jperp_2.Valid := by decide +kernel

/-- Chain certificate of `Leaderboard.Records.FrustratedLadder.Jx_1_Jperp_7_4`
(Jx = 1, Jperp = 7/4, seed (4, 31/2)). -/
def Jx_1_Jperp_7_4 : ChainCertificate where
  s := [38030341e-14, 31905733e-20, 20546309e-32, 84437174e-57, 14259273e-105, 40665374e-203,
      33073453e-398, 21877066e-788, 95721204e-1569, 18325098e-3129, 67161844e-6251, 90214266e-12494,
      16277228e-24979, 52989631e-49951, 5615802e-99893]
  t := [382135e-13, 29205679e-22, 17059434e-36, 58204858e-65, 6775611e-121, 91817809e-236,
      16861021e-463, 56858806e-919, 64658477e-1830, 83614373e-3652, 13982727e-7295, 39103331e-14583,
      3058141e-29157, 18704453e-58308, 69971313e-116609]
  r := 99999999e-2
  ε := 5615802e-99893

/-- Kernel check of `Jx_1_Jperp_7_4`. -/
theorem Jx_1_Jperp_7_4_valid : Jx_1_Jperp_7_4.Valid := by decide +kernel

/-- Chain certificate of `Leaderboard.Records.FrustratedLadder.Jx_1_Jperp_13_8`
(Jx = 1, Jperp = 13/8, seed (4, 30)). -/
def Jx_1_Jperp_13_8 : ChainCertificate where
  s := [62898145e-14, 87991778e-20, 15651301e-31, 48998199e-55, 48016471e-102, 4611163e-195,
      42525649e-384, 36168617e-760, 26163378e-1512, 13690447e-3016, 37485668e-6025, 28103507e-12042,
      15796143e-24076, 49903627e-48145, 4980744e-96281]
  t := [68623761e-15, 94185639e-22, 1774187e-34, 62954791e-63, 79266115e-118, 12566234e-227,
      31582048e-447, 19948516e-886, 79588659e-1765, 1266871e-3520, 32099243e-7035, 20607229e-14062,
      84931578e-28117, 14426746e-56225, 41626201e-112443]
  r := 75175174e-2
  ε := 4980744e-96281

/-- Kernel check of `Jx_1_Jperp_13_8`. -/
theorem Jx_1_Jperp_13_8_valid : Jx_1_Jperp_13_8.Valid := by decide +kernel

end Leaderboard.Chains.FrustratedLadder
