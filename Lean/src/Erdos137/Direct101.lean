import Erdos137.Direct101Leaf000
import Erdos137.Direct101Leaf001
import Erdos137.Direct101Leaf002
import Erdos137.Direct101Leaf003
import Erdos137.Direct101Leaf004
import Erdos137.Direct101Leaf005
import Erdos137.Direct101Leaf006
import Erdos137.Direct101Leaf007
import Erdos137.Direct101Leaf008
import Erdos137.Direct101Leaf009
import Erdos137.Direct101Leaf010
import Erdos137.Direct101Leaf011
import Erdos137.Direct101Leaf012
import Erdos137.ClassDirect
import Erdos137.ClassPlans

namespace Erdos137.Direct
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 30000000
theorem b101_0_1 : Done 2 34 [⟨0,1,1368549052,1553043⟩] :=
  skip (by decide +kernel)

theorem b101_1_2 : Done 2 34 [⟨1,2,36608156,694542⟩] :=
  skip (by decide +kernel)

theorem b101_0_2 : Done 2 34 [⟨0,1,1368549052,1553043⟩,⟨1,2,36608156,694542⟩] :=
  join b101_0_1 b101_1_2

theorem b101_2_3 : Done 2 34 [⟨2,3,17170770,586995⟩] :=
  skip (by decide +kernel)

theorem b101_3_4 : Done 2 34 [⟨3,4,6210503,468260⟩] :=
  skip (by decide +kernel)

theorem b101_2_4 : Done 2 34 [⟨2,3,17170770,586995⟩,⟨3,4,6210503,468260⟩] :=
  join b101_2_3 b101_3_4

theorem b101_0_4 : Done 2 34 [⟨0,1,1368549052,1553043⟩,⟨1,2,36608156,694542⟩,⟨2,3,17170770,586995⟩,⟨3,4,6210503,468260⟩] :=
  join b101_0_2 b101_2_4

theorem b101_4_5 : Done 2 34 [⟨4,5,4264693,430736⟩] :=
  skip (by decide +kernel)

theorem b101_5_6 : Done 2 34 [⟨5,6,2332116,376668⟩] :=
  skip (by decide +kernel)

theorem b101_4_6 : Done 2 34 [⟨4,5,4264693,430736⟩,⟨5,6,2332116,376668⟩] :=
  join b101_4_5 b101_5_6

theorem b101_6_7 : Done 2 34 [⟨6,7,1815786,356292⟩] :=
  skip (by decide +kernel)

theorem b101_7_8 : Done 2 34 [⟨7,8,1181334,323831⟩] :=
  skip (by decide +kernel)

theorem b101_6_8 : Done 2 34 [⟨6,7,1815786,356292⟩,⟨7,8,1181334,323831⟩] :=
  join b101_6_7 b101_7_8

theorem b101_4_8 : Done 2 34 [⟨4,5,4264693,430736⟩,⟨5,6,2332116,376668⟩,⟨6,7,1815786,356292⟩,⟨7,8,1181334,323831⟩] :=
  join b101_4_6 b101_6_8

theorem b101_0_8 : Done 2 34 [⟨0,1,1368549052,1553043⟩,⟨1,2,36608156,694542⟩,⟨2,3,17170770,586995⟩,⟨3,4,6210503,468260⟩,⟨4,5,4264693,430736⟩,⟨5,6,2332116,376668⟩,⟨6,7,1815786,356292⟩,⟨7,8,1181334,323831⟩] :=
  join b101_0_4 b101_4_8

theorem b101_8_9 : Done 2 34 [⟨8,9,979253,310608⟩] :=
  skip (by decide +kernel)

theorem b101_9_10 : Done 2 34 [⟨9,10,701237,288392⟩] :=
  skip (by decide +kernel)

theorem b101_8_10 : Done 2 34 [⟨8,9,979253,310608⟩,⟨9,10,701237,288392⟩] :=
  join b101_8_9 b101_9_10

theorem b101_10_11 : Done 2 34 [⟨10,11,603526,278934⟩] :=
  skip (by decide +kernel)

theorem b101_11_12 : Done 2 34 [⟨11,12,459311,262512⟩] :=
  skip (by decide +kernel)

theorem b101_10_12 : Done 2 34 [⟨10,11,603526,278934⟩,⟨11,12,459311,262512⟩] :=
  join b101_10_11 b101_11_12

theorem b101_8_12 : Done 2 34 [⟨8,9,979253,310608⟩,⟨9,10,701237,288392⟩,⟨10,11,603526,278934⟩,⟨11,12,459311,262512⟩] :=
  join b101_8_10 b101_10_12

theorem b101_12_13 : Done 2 34 [⟨12,13,405327,255318⟩] :=
  skip (by decide +kernel)

theorem b101_13_14 : Done 2 34 [⟨13,14,321733,242544⟩] :=
  skip (by decide +kernel)

theorem b101_12_14 : Done 2 34 [⟨12,13,405327,255318⟩,⟨13,14,321733,242544⟩] :=
  join b101_12_13 b101_13_14

theorem b101_14_15 : Done 2 34 [⟨14,15,289038,236836⟩] :=
  skip (by decide +kernel)

theorem b101_15_16 : Done 2 34 [⟨15,16,236613,226534⟩] :=
  skip (by decide +kernel)

theorem b101_16_17 : Done 2 34 [⟨16,17,215436,221863⟩] :=
  skip (by decide +kernel)

theorem b101_15_17 : Done 2 34 [⟨15,16,236613,226534⟩,⟨16,17,215436,221863⟩] :=
  join b101_15_16 b101_16_17

theorem b101_14_17 : Done 2 34 [⟨14,15,289038,236836⟩,⟨15,16,236613,226534⟩,⟨16,17,215436,221863⟩] :=
  join b101_14_15 b101_15_17

theorem b101_12_17 : Done 2 34 [⟨12,13,405327,255318⟩,⟨13,14,321733,242544⟩,⟨14,15,289038,236836⟩,⟨15,16,236613,226534⟩,⟨16,17,215436,221863⟩] :=
  join b101_12_14 b101_14_17

theorem b101_8_17 : Done 2 34 [⟨8,9,979253,310608⟩,⟨9,10,701237,288392⟩,⟨10,11,603526,278934⟩,⟨11,12,459311,262512⟩,⟨12,13,405327,255318⟩,⟨13,14,321733,242544⟩,⟨14,15,289038,236836⟩,⟨15,16,236613,226534⟩,⟨16,17,215436,221863⟩] :=
  join b101_8_12 b101_12_17

theorem b101_0_17 : Done 2 34 [⟨0,1,1368549052,1553043⟩,⟨1,2,36608156,694542⟩,⟨2,3,17170770,586995⟩,⟨3,4,6210503,468260⟩,⟨4,5,4264693,430736⟩,⟨5,6,2332116,376668⟩,⟨6,7,1815786,356292⟩,⟨7,8,1181334,323831⟩,⟨8,9,979253,310608⟩,⟨9,10,701237,288392⟩,⟨10,11,603526,278934⟩,⟨11,12,459311,262512⟩,⟨12,13,405327,255318⟩,⟨13,14,321733,242544⟩,⟨14,15,289038,236836⟩,⟨15,16,236613,226534⟩,⟨16,17,215436,221863⟩] :=
  join b101_0_8 b101_8_17

theorem b101_17_18 : Done 2 34 [⟨17,18,180567,213326⟩] :=
  skip (by decide +kernel)

theorem j101_34 : Rect 2 34 18 19 1 2596 :=
  horiz r101_0 r101_1

theorem j101_35 : Rect 2 34 18 19 2596 5192 :=
  horiz r101_2 r101_3

theorem j101_36 : Rect 2 34 18 19 1 5192 :=
  horiz j101_34 j101_35

theorem j101_37 : Rect 2 34 18 19 5192 7788 :=
  horiz r101_4 r101_5

theorem j101_38 : Rect 2 34 18 19 7788 10384 :=
  horiz r101_6 r101_7

theorem j101_39 : Rect 2 34 18 19 5192 10384 :=
  horiz j101_37 j101_38

theorem j101_40 : Rect 2 34 18 19 1 10384 :=
  horiz j101_36 j101_39

theorem j101_41 : Rect 2 34 18 19 10384 12979 :=
  horiz r101_8 r101_9

theorem j101_42 : Rect 2 34 18 19 12979 15575 :=
  horiz r101_10 r101_11

theorem j101_43 : Rect 2 34 18 19 10384 15575 :=
  horiz j101_41 j101_42

theorem j101_44 : Rect 2 34 18 19 15575 18171 :=
  horiz r101_12 r101_13

theorem j101_45 : Rect 2 34 18 19 18171 20767 :=
  horiz r101_14 r101_15

theorem j101_46 : Rect 2 34 18 19 15575 20767 :=
  horiz j101_44 j101_45

theorem j101_47 : Rect 2 34 18 19 10384 20767 :=
  horiz j101_43 j101_46

theorem j101_48 : Rect 2 34 18 19 1 20767 :=
  horiz j101_40 j101_47

theorem j101_49 : Rect 2 34 18 19 20767 23362 :=
  horiz r101_16 r101_17

theorem j101_50 : Rect 2 34 18 19 23362 25958 :=
  horiz r101_18 r101_19

theorem j101_51 : Rect 2 34 18 19 20767 25958 :=
  horiz j101_49 j101_50

theorem j101_52 : Rect 2 34 18 19 25958 28554 :=
  horiz r101_20 r101_21

theorem j101_53 : Rect 2 34 18 19 28554 31150 :=
  horiz r101_22 r101_23

theorem j101_54 : Rect 2 34 18 19 25958 31150 :=
  horiz j101_52 j101_53

theorem j101_55 : Rect 2 34 18 19 20767 31150 :=
  horiz j101_51 j101_54

theorem j101_56 : Rect 2 34 18 19 31150 33745 :=
  horiz r101_24 r101_25

theorem j101_57 : Rect 2 34 18 19 33745 36341 :=
  horiz r101_26 r101_27

theorem j101_58 : Rect 2 34 18 19 31150 36341 :=
  horiz j101_56 j101_57

theorem j101_59 : Rect 2 34 18 19 36341 38937 :=
  horiz r101_28 r101_29

theorem j101_60 : Rect 2 34 18 19 38937 41533 :=
  horiz r101_30 r101_31

theorem j101_61 : Rect 2 34 18 19 36341 41533 :=
  horiz j101_59 j101_60

theorem j101_62 : Rect 2 34 18 19 31150 41533 :=
  horiz j101_58 j101_61

theorem j101_63 : Rect 2 34 18 19 20767 41533 :=
  horiz j101_55 j101_62

theorem j101_64 : Rect 2 34 18 19 1 41533 :=
  horiz j101_48 j101_63

theorem j101_65 : Rect 2 34 18 19 41533 44128 :=
  horiz r101_32 r101_33

theorem j101_66 : Rect 2 34 18 19 44128 46724 :=
  horiz r101_34 r101_35

theorem j101_67 : Rect 2 34 18 19 41533 46724 :=
  horiz j101_65 j101_66

theorem j101_68 : Rect 2 34 18 19 46724 49320 :=
  horiz r101_36 r101_37

theorem j101_69 : Rect 2 34 18 19 49320 51916 :=
  horiz r101_38 r101_39

theorem j101_70 : Rect 2 34 18 19 46724 51916 :=
  horiz j101_68 j101_69

theorem j101_71 : Rect 2 34 18 19 41533 51916 :=
  horiz j101_67 j101_70

theorem j101_72 : Rect 2 34 18 19 51916 54511 :=
  horiz r101_40 r101_41

theorem j101_73 : Rect 2 34 18 19 54511 57107 :=
  horiz r101_42 r101_43

theorem j101_74 : Rect 2 34 18 19 51916 57107 :=
  horiz j101_72 j101_73

theorem j101_75 : Rect 2 34 18 19 57107 59703 :=
  horiz r101_44 r101_45

theorem j101_76 : Rect 2 34 18 19 59703 62299 :=
  horiz r101_46 r101_47

theorem j101_77 : Rect 2 34 18 19 57107 62299 :=
  horiz j101_75 j101_76

theorem j101_78 : Rect 2 34 18 19 51916 62299 :=
  horiz j101_74 j101_77

theorem j101_79 : Rect 2 34 18 19 41533 62299 :=
  horiz j101_71 j101_78

theorem j101_80 : Rect 2 34 18 19 62299 64894 :=
  horiz r101_48 r101_49

theorem j101_81 : Rect 2 34 18 19 64894 67490 :=
  horiz r101_50 r101_51

theorem j101_82 : Rect 2 34 18 19 62299 67490 :=
  horiz j101_80 j101_81

theorem j101_83 : Rect 2 34 18 19 67490 70086 :=
  horiz r101_52 r101_53

theorem j101_84 : Rect 2 34 18 19 70086 72682 :=
  horiz r101_54 r101_55

theorem j101_85 : Rect 2 34 18 19 67490 72682 :=
  horiz j101_83 j101_84

theorem j101_86 : Rect 2 34 18 19 62299 72682 :=
  horiz j101_82 j101_85

theorem j101_87 : Rect 2 34 18 19 72682 75277 :=
  horiz r101_56 r101_57

theorem j101_88 : Rect 2 34 18 19 75277 77873 :=
  horiz r101_58 r101_59

theorem j101_89 : Rect 2 34 18 19 72682 77873 :=
  horiz j101_87 j101_88

theorem j101_90 : Rect 2 34 18 19 77873 80469 :=
  horiz r101_60 r101_61

theorem j101_91 : Rect 2 34 18 19 80469 83065 :=
  horiz r101_62 r101_63

theorem j101_92 : Rect 2 34 18 19 77873 83065 :=
  horiz j101_90 j101_91

theorem j101_93 : Rect 2 34 18 19 72682 83065 :=
  horiz j101_89 j101_92

theorem j101_94 : Rect 2 34 18 19 62299 83065 :=
  horiz j101_86 j101_93

theorem j101_95 : Rect 2 34 18 19 41533 83065 :=
  horiz j101_79 j101_94

theorem j101_96 : Rect 2 34 18 19 1 83065 :=
  horiz j101_64 j101_95

theorem j101_97 : Rect 2 34 18 19 83065 85660 :=
  horiz r101_64 r101_65

theorem j101_98 : Rect 2 34 18 19 85660 88256 :=
  horiz r101_66 r101_67

theorem j101_99 : Rect 2 34 18 19 83065 88256 :=
  horiz j101_97 j101_98

theorem j101_100 : Rect 2 34 18 19 88256 90852 :=
  horiz r101_68 r101_69

theorem j101_101 : Rect 2 34 18 19 90852 93448 :=
  horiz r101_70 r101_71

theorem j101_102 : Rect 2 34 18 19 88256 93448 :=
  horiz j101_100 j101_101

theorem j101_103 : Rect 2 34 18 19 83065 93448 :=
  horiz j101_99 j101_102

theorem j101_104 : Rect 2 34 18 19 93448 96043 :=
  horiz r101_72 r101_73

theorem j101_105 : Rect 2 34 18 19 96043 98639 :=
  horiz r101_74 r101_75

theorem j101_106 : Rect 2 34 18 19 93448 98639 :=
  horiz j101_104 j101_105

theorem j101_107 : Rect 2 34 18 19 98639 101235 :=
  horiz r101_76 r101_77

theorem j101_108 : Rect 2 34 18 19 101235 103831 :=
  horiz r101_78 r101_79

theorem j101_109 : Rect 2 34 18 19 98639 103831 :=
  horiz j101_107 j101_108

theorem j101_110 : Rect 2 34 18 19 93448 103831 :=
  horiz j101_106 j101_109

theorem j101_111 : Rect 2 34 18 19 83065 103831 :=
  horiz j101_103 j101_110

theorem j101_112 : Rect 2 34 18 19 103831 106426 :=
  horiz r101_80 r101_81

theorem j101_113 : Rect 2 34 18 19 106426 109022 :=
  horiz r101_82 r101_83

theorem j101_114 : Rect 2 34 18 19 103831 109022 :=
  horiz j101_112 j101_113

theorem j101_115 : Rect 2 34 18 19 109022 111618 :=
  horiz r101_84 r101_85

theorem j101_116 : Rect 2 34 18 19 111618 114214 :=
  horiz r101_86 r101_87

theorem j101_117 : Rect 2 34 18 19 109022 114214 :=
  horiz j101_115 j101_116

theorem j101_118 : Rect 2 34 18 19 103831 114214 :=
  horiz j101_114 j101_117

theorem j101_119 : Rect 2 34 18 19 114214 116809 :=
  horiz r101_88 r101_89

theorem j101_120 : Rect 2 34 18 19 116809 119405 :=
  horiz r101_90 r101_91

theorem j101_121 : Rect 2 34 18 19 114214 119405 :=
  horiz j101_119 j101_120

theorem j101_122 : Rect 2 34 18 19 119405 122001 :=
  horiz r101_92 r101_93

theorem j101_123 : Rect 2 34 18 19 122001 124597 :=
  horiz r101_94 r101_95

theorem j101_124 : Rect 2 34 18 19 119405 124597 :=
  horiz j101_122 j101_123

theorem j101_125 : Rect 2 34 18 19 114214 124597 :=
  horiz j101_121 j101_124

theorem j101_126 : Rect 2 34 18 19 103831 124597 :=
  horiz j101_118 j101_125

theorem j101_127 : Rect 2 34 18 19 83065 124597 :=
  horiz j101_111 j101_126

theorem j101_128 : Rect 2 34 18 19 124597 127192 :=
  horiz r101_96 r101_97

theorem j101_129 : Rect 2 34 18 19 127192 129788 :=
  horiz r101_98 r101_99

theorem j101_130 : Rect 2 34 18 19 124597 129788 :=
  horiz j101_128 j101_129

theorem j101_131 : Rect 2 34 18 19 129788 132384 :=
  horiz r101_100 r101_101

theorem j101_132 : Rect 2 34 18 19 132384 134980 :=
  horiz r101_102 r101_103

theorem j101_133 : Rect 2 34 18 19 129788 134980 :=
  horiz j101_131 j101_132

theorem j101_134 : Rect 2 34 18 19 124597 134980 :=
  horiz j101_130 j101_133

theorem j101_135 : Rect 2 34 18 19 134980 137575 :=
  horiz r101_104 r101_105

theorem j101_136 : Rect 2 34 18 19 137575 140171 :=
  horiz r101_106 r101_107

theorem j101_137 : Rect 2 34 18 19 134980 140171 :=
  horiz j101_135 j101_136

theorem j101_138 : Rect 2 34 18 19 140171 142767 :=
  horiz r101_108 r101_109

theorem j101_139 : Rect 2 34 18 19 142767 145363 :=
  horiz r101_110 r101_111

theorem j101_140 : Rect 2 34 18 19 140171 145363 :=
  horiz j101_138 j101_139

theorem j101_141 : Rect 2 34 18 19 134980 145363 :=
  horiz j101_137 j101_140

theorem j101_142 : Rect 2 34 18 19 124597 145363 :=
  horiz j101_134 j101_141

theorem j101_143 : Rect 2 34 18 19 145363 147958 :=
  horiz r101_112 r101_113

theorem j101_144 : Rect 2 34 18 19 147958 150554 :=
  horiz r101_114 r101_115

theorem j101_145 : Rect 2 34 18 19 145363 150554 :=
  horiz j101_143 j101_144

theorem j101_146 : Rect 2 34 18 19 150554 153150 :=
  horiz r101_116 r101_117

theorem j101_147 : Rect 2 34 18 19 153150 155746 :=
  horiz r101_118 r101_119

theorem j101_148 : Rect 2 34 18 19 150554 155746 :=
  horiz j101_146 j101_147

theorem j101_149 : Rect 2 34 18 19 145363 155746 :=
  horiz j101_145 j101_148

theorem j101_150 : Rect 2 34 18 19 155746 158341 :=
  horiz r101_120 r101_121

theorem j101_151 : Rect 2 34 18 19 158341 160937 :=
  horiz r101_122 r101_123

theorem j101_152 : Rect 2 34 18 19 155746 160937 :=
  horiz j101_150 j101_151

theorem j101_153 : Rect 2 34 18 19 160937 163533 :=
  horiz r101_124 r101_125

theorem j101_154 : Rect 2 34 18 19 163533 166129 :=
  horiz r101_126 r101_127

theorem j101_155 : Rect 2 34 18 19 160937 166129 :=
  horiz j101_153 j101_154

theorem j101_156 : Rect 2 34 18 19 155746 166129 :=
  horiz j101_152 j101_155

theorem j101_157 : Rect 2 34 18 19 145363 166129 :=
  horiz j101_149 j101_156

theorem j101_158 : Rect 2 34 18 19 124597 166129 :=
  horiz j101_142 j101_157

theorem j101_159 : Rect 2 34 18 19 83065 166129 :=
  horiz j101_127 j101_158

theorem j101_160 : Rect 2 34 18 19 1 166129 :=
  horiz j101_96 j101_159

theorem b101_18_19 : Done 2 34 [⟨18,19,166128,0⟩] :=
  one (R := 166128) j101_160

theorem b101_17_19 : Done 2 34 [⟨17,18,180567,213326⟩,⟨18,19,166128,0⟩] :=
  join b101_17_18 b101_18_19

theorem j101_163 : Rect 2 34 19 20 1 2217 :=
  horiz r101_128 r101_129

theorem j101_164 : Rect 2 34 19 20 2217 4433 :=
  horiz r101_130 r101_131

theorem j101_165 : Rect 2 34 19 20 1 4433 :=
  horiz j101_163 j101_164

theorem j101_166 : Rect 2 34 19 20 4433 6649 :=
  horiz r101_132 r101_133

theorem j101_167 : Rect 2 34 19 20 6649 8866 :=
  horiz r101_134 r101_135

theorem j101_168 : Rect 2 34 19 20 4433 8866 :=
  horiz j101_166 j101_167

theorem j101_169 : Rect 2 34 19 20 1 8866 :=
  horiz j101_165 j101_168

theorem j101_170 : Rect 2 34 19 20 8866 11082 :=
  horiz r101_136 r101_137

theorem j101_171 : Rect 2 34 19 20 11082 13299 :=
  horiz r101_138 r101_139

theorem j101_172 : Rect 2 34 19 20 8866 13299 :=
  horiz j101_170 j101_171

theorem j101_173 : Rect 2 34 19 20 13299 15515 :=
  horiz r101_140 r101_141

theorem j101_174 : Rect 2 34 19 20 15515 17732 :=
  horiz r101_142 r101_143

theorem j101_175 : Rect 2 34 19 20 13299 17732 :=
  horiz j101_173 j101_174

theorem j101_176 : Rect 2 34 19 20 8866 17732 :=
  horiz j101_172 j101_175

theorem j101_177 : Rect 2 34 19 20 1 17732 :=
  horiz j101_169 j101_176

theorem j101_178 : Rect 2 34 19 20 17732 19948 :=
  horiz r101_144 r101_145

theorem j101_179 : Rect 2 34 19 20 19948 22165 :=
  horiz r101_146 r101_147

theorem j101_180 : Rect 2 34 19 20 17732 22165 :=
  horiz j101_178 j101_179

theorem j101_181 : Rect 2 34 19 20 22165 24381 :=
  horiz r101_148 r101_149

theorem j101_182 : Rect 2 34 19 20 24381 26598 :=
  horiz r101_150 r101_151

theorem j101_183 : Rect 2 34 19 20 22165 26598 :=
  horiz j101_181 j101_182

theorem j101_184 : Rect 2 34 19 20 17732 26598 :=
  horiz j101_180 j101_183

theorem j101_185 : Rect 2 34 19 20 26598 28814 :=
  horiz r101_152 r101_153

theorem j101_186 : Rect 2 34 19 20 28814 31031 :=
  horiz r101_154 r101_155

theorem j101_187 : Rect 2 34 19 20 26598 31031 :=
  horiz j101_185 j101_186

theorem j101_188 : Rect 2 34 19 20 31031 33247 :=
  horiz r101_156 r101_157

theorem j101_189 : Rect 2 34 19 20 33247 35464 :=
  horiz r101_158 r101_159

theorem j101_190 : Rect 2 34 19 20 31031 35464 :=
  horiz j101_188 j101_189

theorem j101_191 : Rect 2 34 19 20 26598 35464 :=
  horiz j101_187 j101_190

theorem j101_192 : Rect 2 34 19 20 17732 35464 :=
  horiz j101_184 j101_191

theorem j101_193 : Rect 2 34 19 20 1 35464 :=
  horiz j101_177 j101_192

theorem j101_194 : Rect 2 34 19 20 35464 37680 :=
  horiz r101_160 r101_161

theorem j101_195 : Rect 2 34 19 20 37680 39897 :=
  horiz r101_162 r101_163

theorem j101_196 : Rect 2 34 19 20 35464 39897 :=
  horiz j101_194 j101_195

theorem j101_197 : Rect 2 34 19 20 39897 42113 :=
  horiz r101_164 r101_165

theorem j101_198 : Rect 2 34 19 20 42113 44330 :=
  horiz r101_166 r101_167

theorem j101_199 : Rect 2 34 19 20 39897 44330 :=
  horiz j101_197 j101_198

theorem j101_200 : Rect 2 34 19 20 35464 44330 :=
  horiz j101_196 j101_199

theorem j101_201 : Rect 2 34 19 20 44330 46546 :=
  horiz r101_168 r101_169

theorem j101_202 : Rect 2 34 19 20 46546 48763 :=
  horiz r101_170 r101_171

theorem j101_203 : Rect 2 34 19 20 44330 48763 :=
  horiz j101_201 j101_202

theorem j101_204 : Rect 2 34 19 20 48763 50979 :=
  horiz r101_172 r101_173

theorem j101_205 : Rect 2 34 19 20 50979 53196 :=
  horiz r101_174 r101_175

theorem j101_206 : Rect 2 34 19 20 48763 53196 :=
  horiz j101_204 j101_205

theorem j101_207 : Rect 2 34 19 20 44330 53196 :=
  horiz j101_203 j101_206

theorem j101_208 : Rect 2 34 19 20 35464 53196 :=
  horiz j101_200 j101_207

theorem j101_209 : Rect 2 34 19 20 53196 55412 :=
  horiz r101_176 r101_177

theorem j101_210 : Rect 2 34 19 20 55412 57629 :=
  horiz r101_178 r101_179

theorem j101_211 : Rect 2 34 19 20 53196 57629 :=
  horiz j101_209 j101_210

theorem j101_212 : Rect 2 34 19 20 57629 59845 :=
  horiz r101_180 r101_181

theorem j101_213 : Rect 2 34 19 20 59845 62062 :=
  horiz r101_182 r101_183

theorem j101_214 : Rect 2 34 19 20 57629 62062 :=
  horiz j101_212 j101_213

theorem j101_215 : Rect 2 34 19 20 53196 62062 :=
  horiz j101_211 j101_214

theorem j101_216 : Rect 2 34 19 20 62062 64278 :=
  horiz r101_184 r101_185

theorem j101_217 : Rect 2 34 19 20 64278 66495 :=
  horiz r101_186 r101_187

theorem j101_218 : Rect 2 34 19 20 62062 66495 :=
  horiz j101_216 j101_217

theorem j101_219 : Rect 2 34 19 20 66495 68711 :=
  horiz r101_188 r101_189

theorem j101_220 : Rect 2 34 19 20 68711 70928 :=
  horiz r101_190 r101_191

theorem j101_221 : Rect 2 34 19 20 66495 70928 :=
  horiz j101_219 j101_220

theorem j101_222 : Rect 2 34 19 20 62062 70928 :=
  horiz j101_218 j101_221

theorem j101_223 : Rect 2 34 19 20 53196 70928 :=
  horiz j101_215 j101_222

theorem j101_224 : Rect 2 34 19 20 35464 70928 :=
  horiz j101_208 j101_223

theorem j101_225 : Rect 2 34 19 20 1 70928 :=
  horiz j101_193 j101_224

theorem j101_226 : Rect 2 34 19 20 70928 73144 :=
  horiz r101_192 r101_193

theorem j101_227 : Rect 2 34 19 20 73144 75360 :=
  horiz r101_194 r101_195

theorem j101_228 : Rect 2 34 19 20 70928 75360 :=
  horiz j101_226 j101_227

theorem j101_229 : Rect 2 34 19 20 75360 77576 :=
  horiz r101_196 r101_197

theorem j101_230 : Rect 2 34 19 20 77576 79793 :=
  horiz r101_198 r101_199

theorem j101_231 : Rect 2 34 19 20 75360 79793 :=
  horiz j101_229 j101_230

theorem j101_232 : Rect 2 34 19 20 70928 79793 :=
  horiz j101_228 j101_231

theorem j101_233 : Rect 2 34 19 20 79793 82009 :=
  horiz r101_200 r101_201

theorem j101_234 : Rect 2 34 19 20 82009 84226 :=
  horiz r101_202 r101_203

theorem j101_235 : Rect 2 34 19 20 79793 84226 :=
  horiz j101_233 j101_234

theorem j101_236 : Rect 2 34 19 20 84226 86442 :=
  horiz r101_204 r101_205

theorem j101_237 : Rect 2 34 19 20 86442 88659 :=
  horiz r101_206 r101_207

theorem j101_238 : Rect 2 34 19 20 84226 88659 :=
  horiz j101_236 j101_237

theorem j101_239 : Rect 2 34 19 20 79793 88659 :=
  horiz j101_235 j101_238

theorem j101_240 : Rect 2 34 19 20 70928 88659 :=
  horiz j101_232 j101_239

theorem j101_241 : Rect 2 34 19 20 88659 90875 :=
  horiz r101_208 r101_209

theorem j101_242 : Rect 2 34 19 20 90875 93092 :=
  horiz r101_210 r101_211

theorem j101_243 : Rect 2 34 19 20 88659 93092 :=
  horiz j101_241 j101_242

theorem j101_244 : Rect 2 34 19 20 93092 95308 :=
  horiz r101_212 r101_213

theorem j101_245 : Rect 2 34 19 20 95308 97525 :=
  horiz r101_214 r101_215

theorem j101_246 : Rect 2 34 19 20 93092 97525 :=
  horiz j101_244 j101_245

theorem j101_247 : Rect 2 34 19 20 88659 97525 :=
  horiz j101_243 j101_246

theorem j101_248 : Rect 2 34 19 20 97525 99741 :=
  horiz r101_216 r101_217

theorem j101_249 : Rect 2 34 19 20 99741 101958 :=
  horiz r101_218 r101_219

theorem j101_250 : Rect 2 34 19 20 97525 101958 :=
  horiz j101_248 j101_249

theorem j101_251 : Rect 2 34 19 20 101958 104174 :=
  horiz r101_220 r101_221

theorem j101_252 : Rect 2 34 19 20 104174 106391 :=
  horiz r101_222 r101_223

theorem j101_253 : Rect 2 34 19 20 101958 106391 :=
  horiz j101_251 j101_252

theorem j101_254 : Rect 2 34 19 20 97525 106391 :=
  horiz j101_250 j101_253

theorem j101_255 : Rect 2 34 19 20 88659 106391 :=
  horiz j101_247 j101_254

theorem j101_256 : Rect 2 34 19 20 70928 106391 :=
  horiz j101_240 j101_255

theorem j101_257 : Rect 2 34 19 20 106391 108607 :=
  horiz r101_224 r101_225

theorem j101_258 : Rect 2 34 19 20 108607 110824 :=
  horiz r101_226 r101_227

theorem j101_259 : Rect 2 34 19 20 106391 110824 :=
  horiz j101_257 j101_258

theorem j101_260 : Rect 2 34 19 20 110824 113040 :=
  horiz r101_228 r101_229

theorem j101_261 : Rect 2 34 19 20 113040 115257 :=
  horiz r101_230 r101_231

theorem j101_262 : Rect 2 34 19 20 110824 115257 :=
  horiz j101_260 j101_261

theorem j101_263 : Rect 2 34 19 20 106391 115257 :=
  horiz j101_259 j101_262

theorem j101_264 : Rect 2 34 19 20 115257 117473 :=
  horiz r101_232 r101_233

theorem j101_265 : Rect 2 34 19 20 117473 119690 :=
  horiz r101_234 r101_235

theorem j101_266 : Rect 2 34 19 20 115257 119690 :=
  horiz j101_264 j101_265

theorem j101_267 : Rect 2 34 19 20 119690 121906 :=
  horiz r101_236 r101_237

theorem j101_268 : Rect 2 34 19 20 121906 124123 :=
  horiz r101_238 r101_239

theorem j101_269 : Rect 2 34 19 20 119690 124123 :=
  horiz j101_267 j101_268

theorem j101_270 : Rect 2 34 19 20 115257 124123 :=
  horiz j101_266 j101_269

theorem j101_271 : Rect 2 34 19 20 106391 124123 :=
  horiz j101_263 j101_270

theorem j101_272 : Rect 2 34 19 20 124123 126339 :=
  horiz r101_240 r101_241

theorem j101_273 : Rect 2 34 19 20 126339 128556 :=
  horiz r101_242 r101_243

theorem j101_274 : Rect 2 34 19 20 124123 128556 :=
  horiz j101_272 j101_273

theorem j101_275 : Rect 2 34 19 20 128556 130772 :=
  horiz r101_244 r101_245

theorem j101_276 : Rect 2 34 19 20 130772 132989 :=
  horiz r101_246 r101_247

theorem j101_277 : Rect 2 34 19 20 128556 132989 :=
  horiz j101_275 j101_276

theorem j101_278 : Rect 2 34 19 20 124123 132989 :=
  horiz j101_274 j101_277

theorem j101_279 : Rect 2 34 19 20 132989 135205 :=
  horiz r101_248 r101_249

theorem j101_280 : Rect 2 34 19 20 135205 137422 :=
  horiz r101_250 r101_251

theorem j101_281 : Rect 2 34 19 20 132989 137422 :=
  horiz j101_279 j101_280

theorem j101_282 : Rect 2 34 19 20 137422 139638 :=
  horiz r101_252 r101_253

theorem j101_283 : Rect 2 34 19 20 139638 141855 :=
  horiz r101_254 r101_255

theorem j101_284 : Rect 2 34 19 20 137422 141855 :=
  horiz j101_282 j101_283

theorem j101_285 : Rect 2 34 19 20 132989 141855 :=
  horiz j101_281 j101_284

theorem j101_286 : Rect 2 34 19 20 124123 141855 :=
  horiz j101_278 j101_285

theorem j101_287 : Rect 2 34 19 20 106391 141855 :=
  horiz j101_271 j101_286

theorem j101_288 : Rect 2 34 19 20 70928 141855 :=
  horiz j101_256 j101_287

theorem j101_289 : Rect 2 34 19 20 1 141855 :=
  horiz j101_225 j101_288

theorem b101_19_20 : Done 2 34 [⟨19,20,141854,0⟩] :=
  one (R := 141854) j101_289

theorem j101_291 : Rect 2 34 20 21 1 2057 :=
  horiz r101_256 r101_257

theorem j101_292 : Rect 2 34 20 21 2057 4113 :=
  horiz r101_258 r101_259

theorem j101_293 : Rect 2 34 20 21 1 4113 :=
  horiz j101_291 j101_292

theorem j101_294 : Rect 2 34 20 21 4113 6169 :=
  horiz r101_260 r101_261

theorem j101_295 : Rect 2 34 20 21 6169 8226 :=
  horiz r101_262 r101_263

theorem j101_296 : Rect 2 34 20 21 4113 8226 :=
  horiz j101_294 j101_295

theorem j101_297 : Rect 2 34 20 21 1 8226 :=
  horiz j101_293 j101_296

theorem j101_298 : Rect 2 34 20 21 8226 10282 :=
  horiz r101_264 r101_265

theorem j101_299 : Rect 2 34 20 21 10282 12338 :=
  horiz r101_266 r101_267

theorem j101_300 : Rect 2 34 20 21 8226 12338 :=
  horiz j101_298 j101_299

theorem j101_301 : Rect 2 34 20 21 12338 14394 :=
  horiz r101_268 r101_269

theorem j101_302 : Rect 2 34 20 21 14394 16451 :=
  horiz r101_270 r101_271

theorem j101_303 : Rect 2 34 20 21 12338 16451 :=
  horiz j101_301 j101_302

theorem j101_304 : Rect 2 34 20 21 8226 16451 :=
  horiz j101_300 j101_303

theorem j101_305 : Rect 2 34 20 21 1 16451 :=
  horiz j101_297 j101_304

theorem j101_306 : Rect 2 34 20 21 16451 18507 :=
  horiz r101_272 r101_273

theorem j101_307 : Rect 2 34 20 21 18507 20563 :=
  horiz r101_274 r101_275

theorem j101_308 : Rect 2 34 20 21 16451 20563 :=
  horiz j101_306 j101_307

theorem j101_309 : Rect 2 34 20 21 20563 22619 :=
  horiz r101_276 r101_277

theorem j101_310 : Rect 2 34 20 21 22619 24676 :=
  horiz r101_278 r101_279

theorem j101_311 : Rect 2 34 20 21 20563 24676 :=
  horiz j101_309 j101_310

theorem j101_312 : Rect 2 34 20 21 16451 24676 :=
  horiz j101_308 j101_311

theorem j101_313 : Rect 2 34 20 21 24676 26732 :=
  horiz r101_280 r101_281

theorem j101_314 : Rect 2 34 20 21 26732 28788 :=
  horiz r101_282 r101_283

theorem j101_315 : Rect 2 34 20 21 24676 28788 :=
  horiz j101_313 j101_314

theorem j101_316 : Rect 2 34 20 21 28788 30844 :=
  horiz r101_284 r101_285

theorem j101_317 : Rect 2 34 20 21 30844 32901 :=
  horiz r101_286 r101_287

theorem j101_318 : Rect 2 34 20 21 28788 32901 :=
  horiz j101_316 j101_317

theorem j101_319 : Rect 2 34 20 21 24676 32901 :=
  horiz j101_315 j101_318

theorem j101_320 : Rect 2 34 20 21 16451 32901 :=
  horiz j101_312 j101_319

theorem j101_321 : Rect 2 34 20 21 1 32901 :=
  horiz j101_305 j101_320

theorem j101_322 : Rect 2 34 20 21 32901 34957 :=
  horiz r101_288 r101_289

theorem j101_323 : Rect 2 34 20 21 34957 37013 :=
  horiz r101_290 r101_291

theorem j101_324 : Rect 2 34 20 21 32901 37013 :=
  horiz j101_322 j101_323

theorem j101_325 : Rect 2 34 20 21 37013 39069 :=
  horiz r101_292 r101_293

theorem j101_326 : Rect 2 34 20 21 39069 41126 :=
  horiz r101_294 r101_295

theorem j101_327 : Rect 2 34 20 21 37013 41126 :=
  horiz j101_325 j101_326

theorem j101_328 : Rect 2 34 20 21 32901 41126 :=
  horiz j101_324 j101_327

theorem j101_329 : Rect 2 34 20 21 41126 43182 :=
  horiz r101_296 r101_297

theorem j101_330 : Rect 2 34 20 21 43182 45238 :=
  horiz r101_298 r101_299

theorem j101_331 : Rect 2 34 20 21 41126 45238 :=
  horiz j101_329 j101_330

theorem j101_332 : Rect 2 34 20 21 45238 47294 :=
  horiz r101_300 r101_301

theorem j101_333 : Rect 2 34 20 21 47294 49351 :=
  horiz r101_302 r101_303

theorem j101_334 : Rect 2 34 20 21 45238 49351 :=
  horiz j101_332 j101_333

theorem j101_335 : Rect 2 34 20 21 41126 49351 :=
  horiz j101_331 j101_334

theorem j101_336 : Rect 2 34 20 21 32901 49351 :=
  horiz j101_328 j101_335

theorem j101_337 : Rect 2 34 20 21 49351 51407 :=
  horiz r101_304 r101_305

theorem j101_338 : Rect 2 34 20 21 51407 53463 :=
  horiz r101_306 r101_307

theorem j101_339 : Rect 2 34 20 21 49351 53463 :=
  horiz j101_337 j101_338

theorem j101_340 : Rect 2 34 20 21 53463 55519 :=
  horiz r101_308 r101_309

theorem j101_341 : Rect 2 34 20 21 55519 57576 :=
  horiz r101_310 r101_311

theorem j101_342 : Rect 2 34 20 21 53463 57576 :=
  horiz j101_340 j101_341

theorem j101_343 : Rect 2 34 20 21 49351 57576 :=
  horiz j101_339 j101_342

theorem j101_344 : Rect 2 34 20 21 57576 59632 :=
  horiz r101_312 r101_313

theorem j101_345 : Rect 2 34 20 21 59632 61689 :=
  horiz r101_314 r101_315

theorem j101_346 : Rect 2 34 20 21 57576 61689 :=
  horiz j101_344 j101_345

theorem j101_347 : Rect 2 34 20 21 61689 63745 :=
  horiz r101_316 r101_317

theorem j101_348 : Rect 2 34 20 21 63745 65802 :=
  horiz r101_318 r101_319

theorem j101_349 : Rect 2 34 20 21 61689 65802 :=
  horiz j101_347 j101_348

theorem j101_350 : Rect 2 34 20 21 57576 65802 :=
  horiz j101_346 j101_349

theorem j101_351 : Rect 2 34 20 21 49351 65802 :=
  horiz j101_343 j101_350

theorem j101_352 : Rect 2 34 20 21 32901 65802 :=
  horiz j101_336 j101_351

theorem j101_353 : Rect 2 34 20 21 1 65802 :=
  horiz j101_321 j101_352

theorem j101_354 : Rect 2 34 20 21 65802 67858 :=
  horiz r101_320 r101_321

theorem j101_355 : Rect 2 34 20 21 67858 69914 :=
  horiz r101_322 r101_323

theorem j101_356 : Rect 2 34 20 21 65802 69914 :=
  horiz j101_354 j101_355

theorem j101_357 : Rect 2 34 20 21 69914 71970 :=
  horiz r101_324 r101_325

theorem j101_358 : Rect 2 34 20 21 71970 74027 :=
  horiz r101_326 r101_327

theorem j101_359 : Rect 2 34 20 21 69914 74027 :=
  horiz j101_357 j101_358

theorem j101_360 : Rect 2 34 20 21 65802 74027 :=
  horiz j101_356 j101_359

theorem j101_361 : Rect 2 34 20 21 74027 76083 :=
  horiz r101_328 r101_329

theorem j101_362 : Rect 2 34 20 21 76083 78139 :=
  horiz r101_330 r101_331

theorem j101_363 : Rect 2 34 20 21 74027 78139 :=
  horiz j101_361 j101_362

theorem j101_364 : Rect 2 34 20 21 78139 80195 :=
  horiz r101_332 r101_333

theorem j101_365 : Rect 2 34 20 21 80195 82252 :=
  horiz r101_334 r101_335

theorem j101_366 : Rect 2 34 20 21 78139 82252 :=
  horiz j101_364 j101_365

theorem j101_367 : Rect 2 34 20 21 74027 82252 :=
  horiz j101_363 j101_366

theorem j101_368 : Rect 2 34 20 21 65802 82252 :=
  horiz j101_360 j101_367

theorem j101_369 : Rect 2 34 20 21 82252 84308 :=
  horiz r101_336 r101_337

theorem j101_370 : Rect 2 34 20 21 84308 86364 :=
  horiz r101_338 r101_339

theorem j101_371 : Rect 2 34 20 21 82252 86364 :=
  horiz j101_369 j101_370

theorem j101_372 : Rect 2 34 20 21 86364 88420 :=
  horiz r101_340 r101_341

theorem j101_373 : Rect 2 34 20 21 88420 90477 :=
  horiz r101_342 r101_343

theorem j101_374 : Rect 2 34 20 21 86364 90477 :=
  horiz j101_372 j101_373

theorem j101_375 : Rect 2 34 20 21 82252 90477 :=
  horiz j101_371 j101_374

theorem j101_376 : Rect 2 34 20 21 90477 92533 :=
  horiz r101_344 r101_345

theorem j101_377 : Rect 2 34 20 21 92533 94590 :=
  horiz r101_346 r101_347

theorem j101_378 : Rect 2 34 20 21 90477 94590 :=
  horiz j101_376 j101_377

theorem j101_379 : Rect 2 34 20 21 94590 96646 :=
  horiz r101_348 r101_349

theorem j101_380 : Rect 2 34 20 21 96646 98703 :=
  horiz r101_350 r101_351

theorem j101_381 : Rect 2 34 20 21 94590 98703 :=
  horiz j101_379 j101_380

theorem j101_382 : Rect 2 34 20 21 90477 98703 :=
  horiz j101_378 j101_381

theorem j101_383 : Rect 2 34 20 21 82252 98703 :=
  horiz j101_375 j101_382

theorem j101_384 : Rect 2 34 20 21 65802 98703 :=
  horiz j101_368 j101_383

theorem j101_385 : Rect 2 34 20 21 98703 100759 :=
  horiz r101_352 r101_353

theorem j101_386 : Rect 2 34 20 21 100759 102815 :=
  horiz r101_354 r101_355

theorem j101_387 : Rect 2 34 20 21 98703 102815 :=
  horiz j101_385 j101_386

theorem j101_388 : Rect 2 34 20 21 102815 104871 :=
  horiz r101_356 r101_357

theorem j101_389 : Rect 2 34 20 21 104871 106928 :=
  horiz r101_358 r101_359

theorem j101_390 : Rect 2 34 20 21 102815 106928 :=
  horiz j101_388 j101_389

theorem j101_391 : Rect 2 34 20 21 98703 106928 :=
  horiz j101_387 j101_390

theorem j101_392 : Rect 2 34 20 21 106928 108984 :=
  horiz r101_360 r101_361

theorem j101_393 : Rect 2 34 20 21 108984 111040 :=
  horiz r101_362 r101_363

theorem j101_394 : Rect 2 34 20 21 106928 111040 :=
  horiz j101_392 j101_393

theorem j101_395 : Rect 2 34 20 21 111040 113096 :=
  horiz r101_364 r101_365

theorem j101_396 : Rect 2 34 20 21 113096 115153 :=
  horiz r101_366 r101_367

theorem j101_397 : Rect 2 34 20 21 111040 115153 :=
  horiz j101_395 j101_396

theorem j101_398 : Rect 2 34 20 21 106928 115153 :=
  horiz j101_394 j101_397

theorem j101_399 : Rect 2 34 20 21 98703 115153 :=
  horiz j101_391 j101_398

theorem j101_400 : Rect 2 34 20 21 115153 117209 :=
  horiz r101_368 r101_369

theorem j101_401 : Rect 2 34 20 21 117209 119265 :=
  horiz r101_370 r101_371

theorem j101_402 : Rect 2 34 20 21 115153 119265 :=
  horiz j101_400 j101_401

theorem j101_403 : Rect 2 34 20 21 119265 121321 :=
  horiz r101_372 r101_373

theorem j101_404 : Rect 2 34 20 21 121321 123378 :=
  horiz r101_374 r101_375

theorem j101_405 : Rect 2 34 20 21 119265 123378 :=
  horiz j101_403 j101_404

theorem j101_406 : Rect 2 34 20 21 115153 123378 :=
  horiz j101_402 j101_405

theorem j101_407 : Rect 2 34 20 21 123378 125434 :=
  horiz r101_376 r101_377

theorem j101_408 : Rect 2 34 20 21 125434 127491 :=
  horiz r101_378 r101_379

theorem j101_409 : Rect 2 34 20 21 123378 127491 :=
  horiz j101_407 j101_408

theorem j101_410 : Rect 2 34 20 21 127491 129547 :=
  horiz r101_380 r101_381

theorem j101_411 : Rect 2 34 20 21 129547 131604 :=
  horiz r101_382 r101_383

theorem j101_412 : Rect 2 34 20 21 127491 131604 :=
  horiz j101_410 j101_411

theorem j101_413 : Rect 2 34 20 21 123378 131604 :=
  horiz j101_409 j101_412

theorem j101_414 : Rect 2 34 20 21 115153 131604 :=
  horiz j101_406 j101_413

theorem j101_415 : Rect 2 34 20 21 98703 131604 :=
  horiz j101_399 j101_414

theorem j101_416 : Rect 2 34 20 21 65802 131604 :=
  horiz j101_384 j101_415

theorem j101_417 : Rect 2 34 20 21 1 131604 :=
  horiz j101_353 j101_416

theorem b101_20_21 : Done 2 34 [⟨20,21,131603,0⟩] :=
  one (R := 131603) j101_417

theorem b101_19_21 : Done 2 34 [⟨19,20,141854,0⟩,⟨20,21,131603,0⟩] :=
  join b101_19_20 b101_20_21

theorem b101_17_21 : Done 2 34 [⟨17,18,180567,213326⟩,⟨18,19,166128,0⟩,⟨19,20,141854,0⟩,⟨20,21,131603,0⟩] :=
  join b101_17_19 b101_19_21

theorem j101_421 : Rect 2 34 21 22 1 1783 :=
  horiz r101_384 r101_385

theorem j101_422 : Rect 2 34 21 22 1783 3565 :=
  horiz r101_386 r101_387

theorem j101_423 : Rect 2 34 21 22 1 3565 :=
  horiz j101_421 j101_422

theorem j101_424 : Rect 2 34 21 22 3565 5347 :=
  horiz r101_388 r101_389

theorem j101_425 : Rect 2 34 21 22 5347 7130 :=
  horiz r101_390 r101_391

theorem j101_426 : Rect 2 34 21 22 3565 7130 :=
  horiz j101_424 j101_425

theorem j101_427 : Rect 2 34 21 22 1 7130 :=
  horiz j101_423 j101_426

theorem j101_428 : Rect 2 34 21 22 7130 8912 :=
  horiz r101_392 r101_393

theorem j101_429 : Rect 2 34 21 22 8912 10695 :=
  horiz r101_394 r101_395

theorem j101_430 : Rect 2 34 21 22 7130 10695 :=
  horiz j101_428 j101_429

theorem j101_431 : Rect 2 34 21 22 10695 12477 :=
  horiz r101_396 r101_397

theorem j101_432 : Rect 2 34 21 22 12477 14260 :=
  horiz r101_398 r101_399

theorem j101_433 : Rect 2 34 21 22 10695 14260 :=
  horiz j101_431 j101_432

theorem j101_434 : Rect 2 34 21 22 7130 14260 :=
  horiz j101_430 j101_433

theorem j101_435 : Rect 2 34 21 22 1 14260 :=
  horiz j101_427 j101_434

theorem j101_436 : Rect 2 34 21 22 14260 16042 :=
  horiz r101_400 r101_401

theorem j101_437 : Rect 2 34 21 22 16042 17825 :=
  horiz r101_402 r101_403

theorem j101_438 : Rect 2 34 21 22 14260 17825 :=
  horiz j101_436 j101_437

theorem j101_439 : Rect 2 34 21 22 17825 19607 :=
  horiz r101_404 r101_405

theorem j101_440 : Rect 2 34 21 22 19607 21390 :=
  horiz r101_406 r101_407

theorem j101_441 : Rect 2 34 21 22 17825 21390 :=
  horiz j101_439 j101_440

theorem j101_442 : Rect 2 34 21 22 14260 21390 :=
  horiz j101_438 j101_441

theorem j101_443 : Rect 2 34 21 22 21390 23172 :=
  horiz r101_408 r101_409

theorem j101_444 : Rect 2 34 21 22 23172 24955 :=
  horiz r101_410 r101_411

theorem j101_445 : Rect 2 34 21 22 21390 24955 :=
  horiz j101_443 j101_444

theorem j101_446 : Rect 2 34 21 22 24955 26737 :=
  horiz r101_412 r101_413

theorem j101_447 : Rect 2 34 21 22 26737 28520 :=
  horiz r101_414 r101_415

theorem j101_448 : Rect 2 34 21 22 24955 28520 :=
  horiz j101_446 j101_447

theorem j101_449 : Rect 2 34 21 22 21390 28520 :=
  horiz j101_445 j101_448

theorem j101_450 : Rect 2 34 21 22 14260 28520 :=
  horiz j101_442 j101_449

theorem j101_451 : Rect 2 34 21 22 1 28520 :=
  horiz j101_435 j101_450

theorem j101_452 : Rect 2 34 21 22 28520 30302 :=
  horiz r101_416 r101_417

theorem j101_453 : Rect 2 34 21 22 30302 32085 :=
  horiz r101_418 r101_419

theorem j101_454 : Rect 2 34 21 22 28520 32085 :=
  horiz j101_452 j101_453

theorem j101_455 : Rect 2 34 21 22 32085 33867 :=
  horiz r101_420 r101_421

theorem j101_456 : Rect 2 34 21 22 33867 35650 :=
  horiz r101_422 r101_423

theorem j101_457 : Rect 2 34 21 22 32085 35650 :=
  horiz j101_455 j101_456

theorem j101_458 : Rect 2 34 21 22 28520 35650 :=
  horiz j101_454 j101_457

theorem j101_459 : Rect 2 34 21 22 35650 37432 :=
  horiz r101_424 r101_425

theorem j101_460 : Rect 2 34 21 22 37432 39215 :=
  horiz r101_426 r101_427

theorem j101_461 : Rect 2 34 21 22 35650 39215 :=
  horiz j101_459 j101_460

theorem j101_462 : Rect 2 34 21 22 39215 40997 :=
  horiz r101_428 r101_429

theorem j101_463 : Rect 2 34 21 22 40997 42780 :=
  horiz r101_430 r101_431

theorem j101_464 : Rect 2 34 21 22 39215 42780 :=
  horiz j101_462 j101_463

theorem j101_465 : Rect 2 34 21 22 35650 42780 :=
  horiz j101_461 j101_464

theorem j101_466 : Rect 2 34 21 22 28520 42780 :=
  horiz j101_458 j101_465

theorem j101_467 : Rect 2 34 21 22 42780 44562 :=
  horiz r101_432 r101_433

theorem j101_468 : Rect 2 34 21 22 44562 46345 :=
  horiz r101_434 r101_435

theorem j101_469 : Rect 2 34 21 22 42780 46345 :=
  horiz j101_467 j101_468

theorem j101_470 : Rect 2 34 21 22 46345 48127 :=
  horiz r101_436 r101_437

theorem j101_471 : Rect 2 34 21 22 48127 49910 :=
  horiz r101_438 r101_439

theorem j101_472 : Rect 2 34 21 22 46345 49910 :=
  horiz j101_470 j101_471

theorem j101_473 : Rect 2 34 21 22 42780 49910 :=
  horiz j101_469 j101_472

theorem j101_474 : Rect 2 34 21 22 49910 51692 :=
  horiz r101_440 r101_441

theorem j101_475 : Rect 2 34 21 22 51692 53475 :=
  horiz r101_442 r101_443

theorem j101_476 : Rect 2 34 21 22 49910 53475 :=
  horiz j101_474 j101_475

theorem j101_477 : Rect 2 34 21 22 53475 55257 :=
  horiz r101_444 r101_445

theorem j101_478 : Rect 2 34 21 22 55257 57040 :=
  horiz r101_446 r101_447

theorem j101_479 : Rect 2 34 21 22 53475 57040 :=
  horiz j101_477 j101_478

theorem j101_480 : Rect 2 34 21 22 49910 57040 :=
  horiz j101_476 j101_479

theorem j101_481 : Rect 2 34 21 22 42780 57040 :=
  horiz j101_473 j101_480

theorem j101_482 : Rect 2 34 21 22 28520 57040 :=
  horiz j101_466 j101_481

theorem j101_483 : Rect 2 34 21 22 1 57040 :=
  horiz j101_451 j101_482

theorem j101_484 : Rect 2 34 21 22 57040 58822 :=
  horiz r101_448 r101_449

theorem j101_485 : Rect 2 34 21 22 58822 60604 :=
  horiz r101_450 r101_451

theorem j101_486 : Rect 2 34 21 22 57040 60604 :=
  horiz j101_484 j101_485

theorem j101_487 : Rect 2 34 21 22 60604 62386 :=
  horiz r101_452 r101_453

theorem j101_488 : Rect 2 34 21 22 62386 64169 :=
  horiz r101_454 r101_455

theorem j101_489 : Rect 2 34 21 22 60604 64169 :=
  horiz j101_487 j101_488

theorem j101_490 : Rect 2 34 21 22 57040 64169 :=
  horiz j101_486 j101_489

theorem j101_491 : Rect 2 34 21 22 64169 65951 :=
  horiz r101_456 r101_457

theorem j101_492 : Rect 2 34 21 22 65951 67734 :=
  horiz r101_458 r101_459

theorem j101_493 : Rect 2 34 21 22 64169 67734 :=
  horiz j101_491 j101_492

theorem j101_494 : Rect 2 34 21 22 67734 69516 :=
  horiz r101_460 r101_461

theorem j101_495 : Rect 2 34 21 22 69516 71299 :=
  horiz r101_462 r101_463

theorem j101_496 : Rect 2 34 21 22 67734 71299 :=
  horiz j101_494 j101_495

theorem j101_497 : Rect 2 34 21 22 64169 71299 :=
  horiz j101_493 j101_496

theorem j101_498 : Rect 2 34 21 22 57040 71299 :=
  horiz j101_490 j101_497

theorem j101_499 : Rect 2 34 21 22 71299 73081 :=
  horiz r101_464 r101_465

theorem j101_500 : Rect 2 34 21 22 73081 74864 :=
  horiz r101_466 r101_467

theorem j101_501 : Rect 2 34 21 22 71299 74864 :=
  horiz j101_499 j101_500

theorem j101_502 : Rect 2 34 21 22 74864 76646 :=
  horiz r101_468 r101_469

theorem j101_503 : Rect 2 34 21 22 76646 78429 :=
  horiz r101_470 r101_471

theorem j101_504 : Rect 2 34 21 22 74864 78429 :=
  horiz j101_502 j101_503

theorem j101_505 : Rect 2 34 21 22 71299 78429 :=
  horiz j101_501 j101_504

theorem j101_506 : Rect 2 34 21 22 78429 80211 :=
  horiz r101_472 r101_473

theorem j101_507 : Rect 2 34 21 22 80211 81994 :=
  horiz r101_474 r101_475

theorem j101_508 : Rect 2 34 21 22 78429 81994 :=
  horiz j101_506 j101_507

theorem j101_509 : Rect 2 34 21 22 81994 83776 :=
  horiz r101_476 r101_477

theorem j101_510 : Rect 2 34 21 22 83776 85559 :=
  horiz r101_478 r101_479

theorem j101_511 : Rect 2 34 21 22 81994 85559 :=
  horiz j101_509 j101_510

theorem j101_512 : Rect 2 34 21 22 78429 85559 :=
  horiz j101_508 j101_511

theorem j101_513 : Rect 2 34 21 22 71299 85559 :=
  horiz j101_505 j101_512

theorem j101_514 : Rect 2 34 21 22 57040 85559 :=
  horiz j101_498 j101_513

theorem j101_515 : Rect 2 34 21 22 85559 87341 :=
  horiz r101_480 r101_481

theorem j101_516 : Rect 2 34 21 22 87341 89124 :=
  horiz r101_482 r101_483

theorem j101_517 : Rect 2 34 21 22 85559 89124 :=
  horiz j101_515 j101_516

theorem j101_518 : Rect 2 34 21 22 89124 90906 :=
  horiz r101_484 r101_485

theorem j101_519 : Rect 2 34 21 22 90906 92689 :=
  horiz r101_486 r101_487

theorem j101_520 : Rect 2 34 21 22 89124 92689 :=
  horiz j101_518 j101_519

theorem j101_521 : Rect 2 34 21 22 85559 92689 :=
  horiz j101_517 j101_520

theorem j101_522 : Rect 2 34 21 22 92689 94471 :=
  horiz r101_488 r101_489

theorem j101_523 : Rect 2 34 21 22 94471 96254 :=
  horiz r101_490 r101_491

theorem j101_524 : Rect 2 34 21 22 92689 96254 :=
  horiz j101_522 j101_523

theorem j101_525 : Rect 2 34 21 22 96254 98036 :=
  horiz r101_492 r101_493

theorem j101_526 : Rect 2 34 21 22 98036 99819 :=
  horiz r101_494 r101_495

theorem j101_527 : Rect 2 34 21 22 96254 99819 :=
  horiz j101_525 j101_526

theorem j101_528 : Rect 2 34 21 22 92689 99819 :=
  horiz j101_524 j101_527

theorem j101_529 : Rect 2 34 21 22 85559 99819 :=
  horiz j101_521 j101_528

theorem j101_530 : Rect 2 34 21 22 99819 101601 :=
  horiz r101_496 r101_497

theorem j101_531 : Rect 2 34 21 22 101601 103384 :=
  horiz r101_498 r101_499

theorem j101_532 : Rect 2 34 21 22 99819 103384 :=
  horiz j101_530 j101_531

theorem j101_533 : Rect 2 34 21 22 103384 105166 :=
  horiz r101_500 r101_501

theorem j101_534 : Rect 2 34 21 22 105166 106949 :=
  horiz r101_502 r101_503

theorem j101_535 : Rect 2 34 21 22 103384 106949 :=
  horiz j101_533 j101_534

theorem j101_536 : Rect 2 34 21 22 99819 106949 :=
  horiz j101_532 j101_535

theorem j101_537 : Rect 2 34 21 22 106949 108731 :=
  horiz r101_504 r101_505

theorem j101_538 : Rect 2 34 21 22 108731 110514 :=
  horiz r101_506 r101_507

theorem j101_539 : Rect 2 34 21 22 106949 110514 :=
  horiz j101_537 j101_538

theorem j101_540 : Rect 2 34 21 22 110514 112296 :=
  horiz r101_508 r101_509

theorem j101_541 : Rect 2 34 21 22 112296 114079 :=
  horiz r101_510 r101_511

theorem j101_542 : Rect 2 34 21 22 110514 114079 :=
  horiz j101_540 j101_541

theorem j101_543 : Rect 2 34 21 22 106949 114079 :=
  horiz j101_539 j101_542

theorem j101_544 : Rect 2 34 21 22 99819 114079 :=
  horiz j101_536 j101_543

theorem j101_545 : Rect 2 34 21 22 85559 114079 :=
  horiz j101_529 j101_544

theorem j101_546 : Rect 2 34 21 22 57040 114079 :=
  horiz j101_514 j101_545

theorem j101_547 : Rect 2 34 21 22 1 114079 :=
  horiz j101_483 j101_546

theorem b101_21_22 : Done 2 34 [⟨21,22,114078,0⟩] :=
  one (R := 114078) j101_547

theorem j101_549 : Rect 2 34 22 23 1 1665 :=
  horiz r101_512 r101_513

theorem j101_550 : Rect 2 34 22 23 1665 3330 :=
  horiz r101_514 r101_515

theorem j101_551 : Rect 2 34 22 23 1 3330 :=
  horiz j101_549 j101_550

theorem j101_552 : Rect 2 34 22 23 3330 4995 :=
  horiz r101_516 r101_517

theorem j101_553 : Rect 2 34 22 23 4995 6660 :=
  horiz r101_518 r101_519

theorem j101_554 : Rect 2 34 22 23 3330 6660 :=
  horiz j101_552 j101_553

theorem j101_555 : Rect 2 34 22 23 1 6660 :=
  horiz j101_551 j101_554

theorem j101_556 : Rect 2 34 22 23 6660 8325 :=
  horiz r101_520 r101_521

theorem j101_557 : Rect 2 34 22 23 8325 9990 :=
  horiz r101_522 r101_523

theorem j101_558 : Rect 2 34 22 23 6660 9990 :=
  horiz j101_556 j101_557

theorem j101_559 : Rect 2 34 22 23 9990 11655 :=
  horiz r101_524 r101_525

theorem j101_560 : Rect 2 34 22 23 11655 13320 :=
  horiz r101_526 r101_527

theorem j101_561 : Rect 2 34 22 23 9990 13320 :=
  horiz j101_559 j101_560

theorem j101_562 : Rect 2 34 22 23 6660 13320 :=
  horiz j101_558 j101_561

theorem j101_563 : Rect 2 34 22 23 1 13320 :=
  horiz j101_555 j101_562

theorem j101_564 : Rect 2 34 22 23 13320 14985 :=
  horiz r101_528 r101_529

theorem j101_565 : Rect 2 34 22 23 14985 16650 :=
  horiz r101_530 r101_531

theorem j101_566 : Rect 2 34 22 23 13320 16650 :=
  horiz j101_564 j101_565

theorem j101_567 : Rect 2 34 22 23 16650 18315 :=
  horiz r101_532 r101_533

theorem j101_568 : Rect 2 34 22 23 18315 19980 :=
  horiz r101_534 r101_535

theorem j101_569 : Rect 2 34 22 23 16650 19980 :=
  horiz j101_567 j101_568

theorem j101_570 : Rect 2 34 22 23 13320 19980 :=
  horiz j101_566 j101_569

theorem j101_571 : Rect 2 34 22 23 19980 21645 :=
  horiz r101_536 r101_537

theorem j101_572 : Rect 2 34 22 23 21645 23310 :=
  horiz r101_538 r101_539

theorem j101_573 : Rect 2 34 22 23 19980 23310 :=
  horiz j101_571 j101_572

theorem j101_574 : Rect 2 34 22 23 23310 24975 :=
  horiz r101_540 r101_541

theorem j101_575 : Rect 2 34 22 23 24975 26640 :=
  horiz r101_542 r101_543

theorem j101_576 : Rect 2 34 22 23 23310 26640 :=
  horiz j101_574 j101_575

theorem j101_577 : Rect 2 34 22 23 19980 26640 :=
  horiz j101_573 j101_576

theorem j101_578 : Rect 2 34 22 23 13320 26640 :=
  horiz j101_570 j101_577

theorem j101_579 : Rect 2 34 22 23 1 26640 :=
  horiz j101_563 j101_578

theorem j101_580 : Rect 2 34 22 23 26640 28305 :=
  horiz r101_544 r101_545

theorem j101_581 : Rect 2 34 22 23 28305 29970 :=
  horiz r101_546 r101_547

theorem j101_582 : Rect 2 34 22 23 26640 29970 :=
  horiz j101_580 j101_581

theorem j101_583 : Rect 2 34 22 23 29970 31635 :=
  horiz r101_548 r101_549

theorem j101_584 : Rect 2 34 22 23 31635 33300 :=
  horiz r101_550 r101_551

theorem j101_585 : Rect 2 34 22 23 29970 33300 :=
  horiz j101_583 j101_584

theorem j101_586 : Rect 2 34 22 23 26640 33300 :=
  horiz j101_582 j101_585

theorem j101_587 : Rect 2 34 22 23 33300 34965 :=
  horiz r101_552 r101_553

theorem j101_588 : Rect 2 34 22 23 34965 36630 :=
  horiz r101_554 r101_555

theorem j101_589 : Rect 2 34 22 23 33300 36630 :=
  horiz j101_587 j101_588

theorem j101_590 : Rect 2 34 22 23 36630 38295 :=
  horiz r101_556 r101_557

theorem j101_591 : Rect 2 34 22 23 38295 39960 :=
  horiz r101_558 r101_559

theorem j101_592 : Rect 2 34 22 23 36630 39960 :=
  horiz j101_590 j101_591

theorem j101_593 : Rect 2 34 22 23 33300 39960 :=
  horiz j101_589 j101_592

theorem j101_594 : Rect 2 34 22 23 26640 39960 :=
  horiz j101_586 j101_593

theorem j101_595 : Rect 2 34 22 23 39960 41625 :=
  horiz r101_560 r101_561

theorem j101_596 : Rect 2 34 22 23 41625 43290 :=
  horiz r101_562 r101_563

theorem j101_597 : Rect 2 34 22 23 39960 43290 :=
  horiz j101_595 j101_596

theorem j101_598 : Rect 2 34 22 23 43290 44955 :=
  horiz r101_564 r101_565

theorem j101_599 : Rect 2 34 22 23 44955 46620 :=
  horiz r101_566 r101_567

theorem j101_600 : Rect 2 34 22 23 43290 46620 :=
  horiz j101_598 j101_599

theorem j101_601 : Rect 2 34 22 23 39960 46620 :=
  horiz j101_597 j101_600

theorem j101_602 : Rect 2 34 22 23 46620 48285 :=
  horiz r101_568 r101_569

theorem j101_603 : Rect 2 34 22 23 48285 49950 :=
  horiz r101_570 r101_571

theorem j101_604 : Rect 2 34 22 23 46620 49950 :=
  horiz j101_602 j101_603

theorem j101_605 : Rect 2 34 22 23 49950 51615 :=
  horiz r101_572 r101_573

theorem j101_606 : Rect 2 34 22 23 51615 53280 :=
  horiz r101_574 r101_575

theorem j101_607 : Rect 2 34 22 23 49950 53280 :=
  horiz j101_605 j101_606

theorem j101_608 : Rect 2 34 22 23 46620 53280 :=
  horiz j101_604 j101_607

theorem j101_609 : Rect 2 34 22 23 39960 53280 :=
  horiz j101_601 j101_608

theorem j101_610 : Rect 2 34 22 23 26640 53280 :=
  horiz j101_594 j101_609

theorem j101_611 : Rect 2 34 22 23 1 53280 :=
  horiz j101_579 j101_610

theorem j101_612 : Rect 2 34 22 23 53280 54945 :=
  horiz r101_576 r101_577

theorem j101_613 : Rect 2 34 22 23 54945 56610 :=
  horiz r101_578 r101_579

theorem j101_614 : Rect 2 34 22 23 53280 56610 :=
  horiz j101_612 j101_613

theorem j101_615 : Rect 2 34 22 23 56610 58275 :=
  horiz r101_580 r101_581

theorem j101_616 : Rect 2 34 22 23 58275 59940 :=
  horiz r101_582 r101_583

theorem j101_617 : Rect 2 34 22 23 56610 59940 :=
  horiz j101_615 j101_616

theorem j101_618 : Rect 2 34 22 23 53280 59940 :=
  horiz j101_614 j101_617

theorem j101_619 : Rect 2 34 22 23 59940 61605 :=
  horiz r101_584 r101_585

theorem j101_620 : Rect 2 34 22 23 61605 63270 :=
  horiz r101_586 r101_587

theorem j101_621 : Rect 2 34 22 23 59940 63270 :=
  horiz j101_619 j101_620

theorem j101_622 : Rect 2 34 22 23 63270 64935 :=
  horiz r101_588 r101_589

theorem j101_623 : Rect 2 34 22 23 64935 66600 :=
  horiz r101_590 r101_591

theorem j101_624 : Rect 2 34 22 23 63270 66600 :=
  horiz j101_622 j101_623

theorem j101_625 : Rect 2 34 22 23 59940 66600 :=
  horiz j101_621 j101_624

theorem j101_626 : Rect 2 34 22 23 53280 66600 :=
  horiz j101_618 j101_625

theorem j101_627 : Rect 2 34 22 23 66600 68265 :=
  horiz r101_592 r101_593

theorem j101_628 : Rect 2 34 22 23 68265 69930 :=
  horiz r101_594 r101_595

theorem j101_629 : Rect 2 34 22 23 66600 69930 :=
  horiz j101_627 j101_628

theorem j101_630 : Rect 2 34 22 23 69930 71595 :=
  horiz r101_596 r101_597

theorem j101_631 : Rect 2 34 22 23 71595 73260 :=
  horiz r101_598 r101_599

theorem j101_632 : Rect 2 34 22 23 69930 73260 :=
  horiz j101_630 j101_631

theorem j101_633 : Rect 2 34 22 23 66600 73260 :=
  horiz j101_629 j101_632

theorem j101_634 : Rect 2 34 22 23 73260 74925 :=
  horiz r101_600 r101_601

theorem j101_635 : Rect 2 34 22 23 74925 76590 :=
  horiz r101_602 r101_603

theorem j101_636 : Rect 2 34 22 23 73260 76590 :=
  horiz j101_634 j101_635

theorem j101_637 : Rect 2 34 22 23 76590 78255 :=
  horiz r101_604 r101_605

theorem j101_638 : Rect 2 34 22 23 78255 79920 :=
  horiz r101_606 r101_607

theorem j101_639 : Rect 2 34 22 23 76590 79920 :=
  horiz j101_637 j101_638

theorem j101_640 : Rect 2 34 22 23 73260 79920 :=
  horiz j101_636 j101_639

theorem j101_641 : Rect 2 34 22 23 66600 79920 :=
  horiz j101_633 j101_640

theorem j101_642 : Rect 2 34 22 23 53280 79920 :=
  horiz j101_626 j101_641

theorem j101_643 : Rect 2 34 22 23 79920 81585 :=
  horiz r101_608 r101_609

theorem j101_644 : Rect 2 34 22 23 81585 83250 :=
  horiz r101_610 r101_611

theorem j101_645 : Rect 2 34 22 23 79920 83250 :=
  horiz j101_643 j101_644

theorem j101_646 : Rect 2 34 22 23 83250 84915 :=
  horiz r101_612 r101_613

theorem j101_647 : Rect 2 34 22 23 84915 86580 :=
  horiz r101_614 r101_615

theorem j101_648 : Rect 2 34 22 23 83250 86580 :=
  horiz j101_646 j101_647

theorem j101_649 : Rect 2 34 22 23 79920 86580 :=
  horiz j101_645 j101_648

theorem j101_650 : Rect 2 34 22 23 86580 88245 :=
  horiz r101_616 r101_617

theorem j101_651 : Rect 2 34 22 23 88245 89910 :=
  horiz r101_618 r101_619

theorem j101_652 : Rect 2 34 22 23 86580 89910 :=
  horiz j101_650 j101_651

theorem j101_653 : Rect 2 34 22 23 89910 91575 :=
  horiz r101_620 r101_621

theorem j101_654 : Rect 2 34 22 23 91575 93240 :=
  horiz r101_622 r101_623

theorem j101_655 : Rect 2 34 22 23 89910 93240 :=
  horiz j101_653 j101_654

theorem j101_656 : Rect 2 34 22 23 86580 93240 :=
  horiz j101_652 j101_655

theorem j101_657 : Rect 2 34 22 23 79920 93240 :=
  horiz j101_649 j101_656

theorem j101_658 : Rect 2 34 22 23 93240 94905 :=
  horiz r101_624 r101_625

theorem j101_659 : Rect 2 34 22 23 94905 96570 :=
  horiz r101_626 r101_627

theorem j101_660 : Rect 2 34 22 23 93240 96570 :=
  horiz j101_658 j101_659

theorem j101_661 : Rect 2 34 22 23 96570 98235 :=
  horiz r101_628 r101_629

theorem j101_662 : Rect 2 34 22 23 98235 99900 :=
  horiz r101_630 r101_631

theorem j101_663 : Rect 2 34 22 23 96570 99900 :=
  horiz j101_661 j101_662

theorem j101_664 : Rect 2 34 22 23 93240 99900 :=
  horiz j101_660 j101_663

theorem j101_665 : Rect 2 34 22 23 99900 101565 :=
  horiz r101_632 r101_633

theorem j101_666 : Rect 2 34 22 23 101565 103230 :=
  horiz r101_634 r101_635

theorem j101_667 : Rect 2 34 22 23 99900 103230 :=
  horiz j101_665 j101_666

theorem j101_668 : Rect 2 34 22 23 103230 104895 :=
  horiz r101_636 r101_637

theorem j101_669 : Rect 2 34 22 23 104895 106560 :=
  horiz r101_638 r101_639

theorem j101_670 : Rect 2 34 22 23 103230 106560 :=
  horiz j101_668 j101_669

theorem j101_671 : Rect 2 34 22 23 99900 106560 :=
  horiz j101_667 j101_670

theorem j101_672 : Rect 2 34 22 23 93240 106560 :=
  horiz j101_664 j101_671

theorem j101_673 : Rect 2 34 22 23 79920 106560 :=
  horiz j101_657 j101_672

theorem j101_674 : Rect 2 34 22 23 53280 106560 :=
  horiz j101_642 j101_673

theorem j101_675 : Rect 2 34 22 23 1 106560 :=
  horiz j101_611 j101_674

theorem b101_22_23 : Done 2 34 [⟨22,23,106559,0⟩] :=
  one (R := 106559) j101_675

theorem b101_21_23 : Done 2 34 [⟨21,22,114078,0⟩,⟨22,23,106559,0⟩] :=
  join b101_21_22 b101_22_23

theorem j101_678 : Rect 2 34 23 24 1 2923 :=
  horiz r101_640 r101_641

theorem j101_679 : Rect 2 34 23 24 2923 5846 :=
  horiz r101_642 r101_643

theorem j101_680 : Rect 2 34 23 24 1 5846 :=
  horiz j101_678 j101_679

theorem j101_681 : Rect 2 34 23 24 5846 8768 :=
  horiz r101_644 r101_645

theorem j101_682 : Rect 2 34 23 24 8768 11691 :=
  horiz r101_646 r101_647

theorem j101_683 : Rect 2 34 23 24 5846 11691 :=
  horiz j101_681 j101_682

theorem j101_684 : Rect 2 34 23 24 1 11691 :=
  horiz j101_680 j101_683

theorem j101_685 : Rect 2 34 23 24 11691 14613 :=
  horiz r101_648 r101_649

theorem j101_686 : Rect 2 34 23 24 14613 17536 :=
  horiz r101_650 r101_651

theorem j101_687 : Rect 2 34 23 24 11691 17536 :=
  horiz j101_685 j101_686

theorem j101_688 : Rect 2 34 23 24 17536 20459 :=
  horiz r101_652 r101_653

theorem j101_689 : Rect 2 34 23 24 20459 23382 :=
  horiz r101_654 r101_655

theorem j101_690 : Rect 2 34 23 24 17536 23382 :=
  horiz j101_688 j101_689

theorem j101_691 : Rect 2 34 23 24 11691 23382 :=
  horiz j101_687 j101_690

theorem j101_692 : Rect 2 34 23 24 1 23382 :=
  horiz j101_684 j101_691

theorem j101_693 : Rect 2 34 23 24 23382 26304 :=
  horiz r101_656 r101_657

theorem j101_694 : Rect 2 34 23 24 26304 29227 :=
  horiz r101_658 r101_659

theorem j101_695 : Rect 2 34 23 24 23382 29227 :=
  horiz j101_693 j101_694

theorem j101_696 : Rect 2 34 23 24 29227 32149 :=
  horiz r101_660 r101_661

theorem j101_697 : Rect 2 34 23 24 32149 35072 :=
  horiz r101_662 r101_663

theorem j101_698 : Rect 2 34 23 24 29227 35072 :=
  horiz j101_696 j101_697

theorem j101_699 : Rect 2 34 23 24 23382 35072 :=
  horiz j101_695 j101_698

theorem j101_700 : Rect 2 34 23 24 35072 37994 :=
  horiz r101_664 r101_665

theorem j101_701 : Rect 2 34 23 24 37994 40917 :=
  horiz r101_666 r101_667

theorem j101_702 : Rect 2 34 23 24 35072 40917 :=
  horiz j101_700 j101_701

theorem j101_703 : Rect 2 34 23 24 40917 43840 :=
  horiz r101_668 r101_669

theorem j101_704 : Rect 2 34 23 24 43840 46763 :=
  horiz r101_670 r101_671

theorem j101_705 : Rect 2 34 23 24 40917 46763 :=
  horiz j101_703 j101_704

theorem j101_706 : Rect 2 34 23 24 35072 46763 :=
  horiz j101_702 j101_705

theorem j101_707 : Rect 2 34 23 24 23382 46763 :=
  horiz j101_699 j101_706

theorem j101_708 : Rect 2 34 23 24 1 46763 :=
  horiz j101_692 j101_707

theorem j101_709 : Rect 2 34 23 24 46763 49685 :=
  horiz r101_672 r101_673

theorem j101_710 : Rect 2 34 23 24 49685 52608 :=
  horiz r101_674 r101_675

theorem j101_711 : Rect 2 34 23 24 46763 52608 :=
  horiz j101_709 j101_710

theorem j101_712 : Rect 2 34 23 24 52608 55530 :=
  horiz r101_676 r101_677

theorem j101_713 : Rect 2 34 23 24 55530 58453 :=
  horiz r101_678 r101_679

theorem j101_714 : Rect 2 34 23 24 52608 58453 :=
  horiz j101_712 j101_713

theorem j101_715 : Rect 2 34 23 24 46763 58453 :=
  horiz j101_711 j101_714

theorem j101_716 : Rect 2 34 23 24 58453 61375 :=
  horiz r101_680 r101_681

theorem j101_717 : Rect 2 34 23 24 61375 64298 :=
  horiz r101_682 r101_683

theorem j101_718 : Rect 2 34 23 24 58453 64298 :=
  horiz j101_716 j101_717

theorem j101_719 : Rect 2 34 23 24 64298 67221 :=
  horiz r101_684 r101_685

theorem j101_720 : Rect 2 34 23 24 67221 70144 :=
  horiz r101_686 r101_687

theorem j101_721 : Rect 2 34 23 24 64298 70144 :=
  horiz j101_719 j101_720

theorem j101_722 : Rect 2 34 23 24 58453 70144 :=
  horiz j101_718 j101_721

theorem j101_723 : Rect 2 34 23 24 46763 70144 :=
  horiz j101_715 j101_722

theorem j101_724 : Rect 2 34 23 24 70144 73066 :=
  horiz r101_688 r101_689

theorem j101_725 : Rect 2 34 23 24 73066 75989 :=
  horiz r101_690 r101_691

theorem j101_726 : Rect 2 34 23 24 70144 75989 :=
  horiz j101_724 j101_725

theorem j101_727 : Rect 2 34 23 24 75989 78912 :=
  horiz r101_692 r101_693

theorem j101_728 : Rect 2 34 23 24 78912 81835 :=
  horiz r101_694 r101_695

theorem j101_729 : Rect 2 34 23 24 75989 81835 :=
  horiz j101_727 j101_728

theorem j101_730 : Rect 2 34 23 24 70144 81835 :=
  horiz j101_726 j101_729

theorem j101_731 : Rect 2 34 23 24 81835 84757 :=
  horiz r101_696 r101_697

theorem j101_732 : Rect 2 34 23 24 84757 87680 :=
  horiz r101_698 r101_699

theorem j101_733 : Rect 2 34 23 24 81835 87680 :=
  horiz j101_731 j101_732

theorem j101_734 : Rect 2 34 23 24 87680 90603 :=
  horiz r101_700 r101_701

theorem j101_735 : Rect 2 34 23 24 90603 93526 :=
  horiz r101_702 r101_703

theorem j101_736 : Rect 2 34 23 24 87680 93526 :=
  horiz j101_734 j101_735

theorem j101_737 : Rect 2 34 23 24 81835 93526 :=
  horiz j101_733 j101_736

theorem j101_738 : Rect 2 34 23 24 70144 93526 :=
  horiz j101_730 j101_737

theorem j101_739 : Rect 2 34 23 24 46763 93526 :=
  horiz j101_723 j101_738

theorem j101_740 : Rect 2 34 23 24 1 93526 :=
  horiz j101_708 j101_739

theorem b101_23_24 : Done 2 34 [⟨23,24,93525,0⟩] :=
  one (R := 93525) j101_740

theorem j101_742 : Rect 2 34 24 25 1 2746 :=
  horiz r101_704 r101_705

theorem j101_743 : Rect 2 34 24 25 2746 5492 :=
  horiz r101_706 r101_707

theorem j101_744 : Rect 2 34 24 25 1 5492 :=
  horiz j101_742 j101_743

theorem j101_745 : Rect 2 34 24 25 5492 8237 :=
  horiz r101_708 r101_709

theorem j101_746 : Rect 2 34 24 25 8237 10983 :=
  horiz r101_710 r101_711

theorem j101_747 : Rect 2 34 24 25 5492 10983 :=
  horiz j101_745 j101_746

theorem j101_748 : Rect 2 34 24 25 1 10983 :=
  horiz j101_744 j101_747

theorem j101_749 : Rect 2 34 24 25 10983 13728 :=
  horiz r101_712 r101_713

theorem j101_750 : Rect 2 34 24 25 13728 16474 :=
  horiz r101_714 r101_715

theorem j101_751 : Rect 2 34 24 25 10983 16474 :=
  horiz j101_749 j101_750

theorem j101_752 : Rect 2 34 24 25 16474 19219 :=
  horiz r101_716 r101_717

theorem j101_753 : Rect 2 34 24 25 19219 21965 :=
  horiz r101_718 r101_719

theorem j101_754 : Rect 2 34 24 25 16474 21965 :=
  horiz j101_752 j101_753

theorem j101_755 : Rect 2 34 24 25 10983 21965 :=
  horiz j101_751 j101_754

theorem j101_756 : Rect 2 34 24 25 1 21965 :=
  horiz j101_748 j101_755

theorem j101_757 : Rect 2 34 24 25 21965 24710 :=
  horiz r101_720 r101_721

theorem j101_758 : Rect 2 34 24 25 24710 27456 :=
  horiz r101_722 r101_723

theorem j101_759 : Rect 2 34 24 25 21965 27456 :=
  horiz j101_757 j101_758

theorem j101_760 : Rect 2 34 24 25 27456 30201 :=
  horiz r101_724 r101_725

theorem j101_761 : Rect 2 34 24 25 30201 32947 :=
  horiz r101_726 r101_727

theorem j101_762 : Rect 2 34 24 25 27456 32947 :=
  horiz j101_760 j101_761

theorem j101_763 : Rect 2 34 24 25 21965 32947 :=
  horiz j101_759 j101_762

theorem j101_764 : Rect 2 34 24 25 32947 35692 :=
  horiz r101_728 r101_729

theorem j101_765 : Rect 2 34 24 25 35692 38438 :=
  horiz r101_730 r101_731

theorem j101_766 : Rect 2 34 24 25 32947 38438 :=
  horiz j101_764 j101_765

theorem j101_767 : Rect 2 34 24 25 38438 41184 :=
  horiz r101_732 r101_733

theorem j101_768 : Rect 2 34 24 25 41184 43930 :=
  horiz r101_734 r101_735

theorem j101_769 : Rect 2 34 24 25 38438 43930 :=
  horiz j101_767 j101_768

theorem j101_770 : Rect 2 34 24 25 32947 43930 :=
  horiz j101_766 j101_769

theorem j101_771 : Rect 2 34 24 25 21965 43930 :=
  horiz j101_763 j101_770

theorem j101_772 : Rect 2 34 24 25 1 43930 :=
  horiz j101_756 j101_771

theorem j101_773 : Rect 2 34 24 25 43930 46675 :=
  horiz r101_736 r101_737

theorem j101_774 : Rect 2 34 24 25 46675 49421 :=
  horiz r101_738 r101_739

theorem j101_775 : Rect 2 34 24 25 43930 49421 :=
  horiz j101_773 j101_774

theorem j101_776 : Rect 2 34 24 25 49421 52166 :=
  horiz r101_740 r101_741

theorem j101_777 : Rect 2 34 24 25 52166 54912 :=
  horiz r101_742 r101_743

theorem j101_778 : Rect 2 34 24 25 49421 54912 :=
  horiz j101_776 j101_777

theorem j101_779 : Rect 2 34 24 25 43930 54912 :=
  horiz j101_775 j101_778

theorem j101_780 : Rect 2 34 24 25 54912 57657 :=
  horiz r101_744 r101_745

theorem j101_781 : Rect 2 34 24 25 57657 60403 :=
  horiz r101_746 r101_747

theorem j101_782 : Rect 2 34 24 25 54912 60403 :=
  horiz j101_780 j101_781

theorem j101_783 : Rect 2 34 24 25 60403 63148 :=
  horiz r101_748 r101_749

theorem j101_784 : Rect 2 34 24 25 63148 65894 :=
  horiz r101_750 r101_751

theorem j101_785 : Rect 2 34 24 25 60403 65894 :=
  horiz j101_783 j101_784

theorem j101_786 : Rect 2 34 24 25 54912 65894 :=
  horiz j101_782 j101_785

theorem j101_787 : Rect 2 34 24 25 43930 65894 :=
  horiz j101_779 j101_786

theorem j101_788 : Rect 2 34 24 25 65894 68639 :=
  horiz r101_752 r101_753

theorem j101_789 : Rect 2 34 24 25 68639 71385 :=
  horiz r101_754 r101_755

theorem j101_790 : Rect 2 34 24 25 65894 71385 :=
  horiz j101_788 j101_789

theorem j101_791 : Rect 2 34 24 25 71385 74130 :=
  horiz r101_756 r101_757

theorem j101_792 : Rect 2 34 24 25 74130 76876 :=
  horiz r101_758 r101_759

theorem j101_793 : Rect 2 34 24 25 71385 76876 :=
  horiz j101_791 j101_792

theorem j101_794 : Rect 2 34 24 25 65894 76876 :=
  horiz j101_790 j101_793

theorem j101_795 : Rect 2 34 24 25 76876 79621 :=
  horiz r101_760 r101_761

theorem j101_796 : Rect 2 34 24 25 79621 82367 :=
  horiz r101_762 r101_763

theorem j101_797 : Rect 2 34 24 25 76876 82367 :=
  horiz j101_795 j101_796

theorem j101_798 : Rect 2 34 24 25 82367 85113 :=
  horiz r101_764 r101_765

theorem j101_799 : Rect 2 34 24 25 85113 87859 :=
  horiz r101_766 r101_767

theorem j101_800 : Rect 2 34 24 25 82367 87859 :=
  horiz j101_798 j101_799

theorem j101_801 : Rect 2 34 24 25 76876 87859 :=
  horiz j101_797 j101_800

theorem j101_802 : Rect 2 34 24 25 65894 87859 :=
  horiz j101_794 j101_801

theorem j101_803 : Rect 2 34 24 25 43930 87859 :=
  horiz j101_787 j101_802

theorem j101_804 : Rect 2 34 24 25 1 87859 :=
  horiz j101_772 j101_803

theorem b101_24_25 : Done 2 34 [⟨24,25,87858,0⟩] :=
  one (R := 87858) j101_804

theorem b101_23_25 : Done 2 34 [⟨23,24,93525,0⟩,⟨24,25,87858,0⟩] :=
  join b101_23_24 b101_24_25

theorem b101_21_25 : Done 2 34 [⟨21,22,114078,0⟩,⟨22,23,106559,0⟩,⟨23,24,93525,0⟩,⟨24,25,87858,0⟩] :=
  join b101_21_23 b101_23_25

theorem b101_17_25 : Done 2 34 [⟨17,18,180567,213326⟩,⟨18,19,166128,0⟩,⟨19,20,141854,0⟩,⟨20,21,131603,0⟩,⟨21,22,114078,0⟩,⟨22,23,106559,0⟩,⟨23,24,93525,0⟩,⟨24,25,87858,0⟩] :=
  join b101_17_21 b101_21_25

theorem j101_809 : Rect 2 34 25 26 1 2436 :=
  horiz r101_768 r101_769

theorem j101_810 : Rect 2 34 25 26 2436 4871 :=
  horiz r101_770 r101_771

theorem j101_811 : Rect 2 34 25 26 1 4871 :=
  horiz j101_809 j101_810

theorem j101_812 : Rect 2 34 25 26 4871 7306 :=
  horiz r101_772 r101_773

theorem j101_813 : Rect 2 34 25 26 7306 9741 :=
  horiz r101_774 r101_775

theorem j101_814 : Rect 2 34 25 26 4871 9741 :=
  horiz j101_812 j101_813

theorem j101_815 : Rect 2 34 25 26 1 9741 :=
  horiz j101_811 j101_814

theorem j101_816 : Rect 2 34 25 26 9741 12176 :=
  horiz r101_776 r101_777

theorem j101_817 : Rect 2 34 25 26 12176 14611 :=
  horiz r101_778 r101_779

theorem j101_818 : Rect 2 34 25 26 9741 14611 :=
  horiz j101_816 j101_817

theorem j101_819 : Rect 2 34 25 26 14611 17046 :=
  horiz r101_780 r101_781

theorem j101_820 : Rect 2 34 25 26 17046 19481 :=
  horiz r101_782 r101_783

theorem j101_821 : Rect 2 34 25 26 14611 19481 :=
  horiz j101_819 j101_820

theorem j101_822 : Rect 2 34 25 26 9741 19481 :=
  horiz j101_818 j101_821

theorem j101_823 : Rect 2 34 25 26 1 19481 :=
  horiz j101_815 j101_822

theorem j101_824 : Rect 2 34 25 26 19481 21916 :=
  horiz r101_784 r101_785

theorem j101_825 : Rect 2 34 25 26 21916 24351 :=
  horiz r101_786 r101_787

theorem j101_826 : Rect 2 34 25 26 19481 24351 :=
  horiz j101_824 j101_825

theorem j101_827 : Rect 2 34 25 26 24351 26786 :=
  horiz r101_788 r101_789

theorem j101_828 : Rect 2 34 25 26 26786 29221 :=
  horiz r101_790 r101_791

theorem j101_829 : Rect 2 34 25 26 24351 29221 :=
  horiz j101_827 j101_828

theorem j101_830 : Rect 2 34 25 26 19481 29221 :=
  horiz j101_826 j101_829

theorem j101_831 : Rect 2 34 25 26 29221 31656 :=
  horiz r101_792 r101_793

theorem j101_832 : Rect 2 34 25 26 31656 34091 :=
  horiz r101_794 r101_795

theorem j101_833 : Rect 2 34 25 26 29221 34091 :=
  horiz j101_831 j101_832

theorem j101_834 : Rect 2 34 25 26 34091 36526 :=
  horiz r101_796 r101_797

theorem j101_835 : Rect 2 34 25 26 36526 38961 :=
  horiz r101_798 r101_799

theorem j101_836 : Rect 2 34 25 26 34091 38961 :=
  horiz j101_834 j101_835

theorem j101_837 : Rect 2 34 25 26 29221 38961 :=
  horiz j101_833 j101_836

theorem j101_838 : Rect 2 34 25 26 19481 38961 :=
  horiz j101_830 j101_837

theorem j101_839 : Rect 2 34 25 26 1 38961 :=
  horiz j101_823 j101_838

theorem j101_840 : Rect 2 34 25 26 38961 41396 :=
  horiz r101_800 r101_801

theorem j101_841 : Rect 2 34 25 26 41396 43831 :=
  horiz r101_802 r101_803

theorem j101_842 : Rect 2 34 25 26 38961 43831 :=
  horiz j101_840 j101_841

theorem j101_843 : Rect 2 34 25 26 43831 46266 :=
  horiz r101_804 r101_805

theorem j101_844 : Rect 2 34 25 26 46266 48701 :=
  horiz r101_806 r101_807

theorem j101_845 : Rect 2 34 25 26 43831 48701 :=
  horiz j101_843 j101_844

theorem j101_846 : Rect 2 34 25 26 38961 48701 :=
  horiz j101_842 j101_845

theorem j101_847 : Rect 2 34 25 26 48701 51136 :=
  horiz r101_808 r101_809

theorem j101_848 : Rect 2 34 25 26 51136 53571 :=
  horiz r101_810 r101_811

theorem j101_849 : Rect 2 34 25 26 48701 53571 :=
  horiz j101_847 j101_848

theorem j101_850 : Rect 2 34 25 26 53571 56006 :=
  horiz r101_812 r101_813

theorem j101_851 : Rect 2 34 25 26 56006 58441 :=
  horiz r101_814 r101_815

theorem j101_852 : Rect 2 34 25 26 53571 58441 :=
  horiz j101_850 j101_851

theorem j101_853 : Rect 2 34 25 26 48701 58441 :=
  horiz j101_849 j101_852

theorem j101_854 : Rect 2 34 25 26 38961 58441 :=
  horiz j101_846 j101_853

theorem j101_855 : Rect 2 34 25 26 58441 60876 :=
  horiz r101_816 r101_817

theorem j101_856 : Rect 2 34 25 26 60876 63311 :=
  horiz r101_818 r101_819

theorem j101_857 : Rect 2 34 25 26 58441 63311 :=
  horiz j101_855 j101_856

theorem j101_858 : Rect 2 34 25 26 63311 65746 :=
  horiz r101_820 r101_821

theorem j101_859 : Rect 2 34 25 26 65746 68181 :=
  horiz r101_822 r101_823

theorem j101_860 : Rect 2 34 25 26 63311 68181 :=
  horiz j101_858 j101_859

theorem j101_861 : Rect 2 34 25 26 58441 68181 :=
  horiz j101_857 j101_860

theorem j101_862 : Rect 2 34 25 26 68181 70616 :=
  horiz r101_824 r101_825

theorem j101_863 : Rect 2 34 25 26 70616 73051 :=
  horiz r101_826 r101_827

theorem j101_864 : Rect 2 34 25 26 68181 73051 :=
  horiz j101_862 j101_863

theorem j101_865 : Rect 2 34 25 26 73051 75486 :=
  horiz r101_828 r101_829

theorem j101_866 : Rect 2 34 25 26 75486 77922 :=
  horiz r101_830 r101_831

theorem j101_867 : Rect 2 34 25 26 73051 77922 :=
  horiz j101_865 j101_866

theorem j101_868 : Rect 2 34 25 26 68181 77922 :=
  horiz j101_864 j101_867

theorem j101_869 : Rect 2 34 25 26 58441 77922 :=
  horiz j101_861 j101_868

theorem j101_870 : Rect 2 34 25 26 38961 77922 :=
  horiz j101_854 j101_869

theorem j101_871 : Rect 2 34 25 26 1 77922 :=
  horiz j101_839 j101_870

theorem b101_25_26 : Done 2 34 [⟨25,26,77921,0⟩] :=
  one (R := 77921) j101_871

theorem j101_873 : Rect 2 34 26 27 1 2299 :=
  horiz r101_832 r101_833

theorem j101_874 : Rect 2 34 26 27 2299 4598 :=
  horiz r101_834 r101_835

theorem j101_875 : Rect 2 34 26 27 1 4598 :=
  horiz j101_873 j101_874

theorem j101_876 : Rect 2 34 26 27 4598 6896 :=
  horiz r101_836 r101_837

theorem j101_877 : Rect 2 34 26 27 6896 9195 :=
  horiz r101_838 r101_839

theorem j101_878 : Rect 2 34 26 27 4598 9195 :=
  horiz j101_876 j101_877

theorem j101_879 : Rect 2 34 26 27 1 9195 :=
  horiz j101_875 j101_878

theorem j101_880 : Rect 2 34 26 27 9195 11493 :=
  horiz r101_840 r101_841

theorem j101_881 : Rect 2 34 26 27 11493 13792 :=
  horiz r101_842 r101_843

theorem j101_882 : Rect 2 34 26 27 9195 13792 :=
  horiz j101_880 j101_881

theorem j101_883 : Rect 2 34 26 27 13792 16090 :=
  horiz r101_844 r101_845

theorem j101_884 : Rect 2 34 26 27 16090 18389 :=
  horiz r101_846 r101_847

theorem j101_885 : Rect 2 34 26 27 13792 18389 :=
  horiz j101_883 j101_884

theorem j101_886 : Rect 2 34 26 27 9195 18389 :=
  horiz j101_882 j101_885

theorem j101_887 : Rect 2 34 26 27 1 18389 :=
  horiz j101_879 j101_886

theorem j101_888 : Rect 2 34 26 27 18389 20687 :=
  horiz r101_848 r101_849

theorem j101_889 : Rect 2 34 26 27 20687 22986 :=
  horiz r101_850 r101_851

theorem j101_890 : Rect 2 34 26 27 18389 22986 :=
  horiz j101_888 j101_889

theorem j101_891 : Rect 2 34 26 27 22986 25284 :=
  horiz r101_852 r101_853

theorem j101_892 : Rect 2 34 26 27 25284 27583 :=
  horiz r101_854 r101_855

theorem j101_893 : Rect 2 34 26 27 22986 27583 :=
  horiz j101_891 j101_892

theorem j101_894 : Rect 2 34 26 27 18389 27583 :=
  horiz j101_890 j101_893

theorem j101_895 : Rect 2 34 26 27 27583 29881 :=
  horiz r101_856 r101_857

theorem j101_896 : Rect 2 34 26 27 29881 32180 :=
  horiz r101_858 r101_859

theorem j101_897 : Rect 2 34 26 27 27583 32180 :=
  horiz j101_895 j101_896

theorem j101_898 : Rect 2 34 26 27 32180 34478 :=
  horiz r101_860 r101_861

theorem j101_899 : Rect 2 34 26 27 34478 36777 :=
  horiz r101_862 r101_863

theorem j101_900 : Rect 2 34 26 27 32180 36777 :=
  horiz j101_898 j101_899

theorem j101_901 : Rect 2 34 26 27 27583 36777 :=
  horiz j101_897 j101_900

theorem j101_902 : Rect 2 34 26 27 18389 36777 :=
  horiz j101_894 j101_901

theorem j101_903 : Rect 2 34 26 27 1 36777 :=
  horiz j101_887 j101_902

theorem j101_904 : Rect 2 34 26 27 36777 39075 :=
  horiz r101_864 r101_865

theorem j101_905 : Rect 2 34 26 27 39075 41374 :=
  horiz r101_866 r101_867

theorem j101_906 : Rect 2 34 26 27 36777 41374 :=
  horiz j101_904 j101_905

theorem j101_907 : Rect 2 34 26 27 41374 43672 :=
  horiz r101_868 r101_869

theorem j101_908 : Rect 2 34 26 27 43672 45971 :=
  horiz r101_870 r101_871

theorem j101_909 : Rect 2 34 26 27 41374 45971 :=
  horiz j101_907 j101_908

theorem j101_910 : Rect 2 34 26 27 36777 45971 :=
  horiz j101_906 j101_909

theorem j101_911 : Rect 2 34 26 27 45971 48269 :=
  horiz r101_872 r101_873

theorem j101_912 : Rect 2 34 26 27 48269 50568 :=
  horiz r101_874 r101_875

theorem j101_913 : Rect 2 34 26 27 45971 50568 :=
  horiz j101_911 j101_912

theorem j101_914 : Rect 2 34 26 27 50568 52866 :=
  horiz r101_876 r101_877

theorem j101_915 : Rect 2 34 26 27 52866 55165 :=
  horiz r101_878 r101_879

theorem j101_916 : Rect 2 34 26 27 50568 55165 :=
  horiz j101_914 j101_915

theorem j101_917 : Rect 2 34 26 27 45971 55165 :=
  horiz j101_913 j101_916

theorem j101_918 : Rect 2 34 26 27 36777 55165 :=
  horiz j101_910 j101_917

theorem j101_919 : Rect 2 34 26 27 55165 57463 :=
  horiz r101_880 r101_881

theorem j101_920 : Rect 2 34 26 27 57463 59762 :=
  horiz r101_882 r101_883

theorem j101_921 : Rect 2 34 26 27 55165 59762 :=
  horiz j101_919 j101_920

theorem j101_922 : Rect 2 34 26 27 59762 62060 :=
  horiz r101_884 r101_885

theorem j101_923 : Rect 2 34 26 27 62060 64359 :=
  horiz r101_886 r101_887

theorem j101_924 : Rect 2 34 26 27 59762 64359 :=
  horiz j101_922 j101_923

theorem j101_925 : Rect 2 34 26 27 55165 64359 :=
  horiz j101_921 j101_924

theorem j101_926 : Rect 2 34 26 27 64359 66657 :=
  horiz r101_888 r101_889

theorem j101_927 : Rect 2 34 26 27 66657 68956 :=
  horiz r101_890 r101_891

theorem j101_928 : Rect 2 34 26 27 64359 68956 :=
  horiz j101_926 j101_927

theorem j101_929 : Rect 2 34 26 27 68956 71254 :=
  horiz r101_892 r101_893

theorem j101_930 : Rect 2 34 26 27 71254 73553 :=
  horiz r101_894 r101_895

theorem j101_931 : Rect 2 34 26 27 68956 73553 :=
  horiz j101_929 j101_930

theorem j101_932 : Rect 2 34 26 27 64359 73553 :=
  horiz j101_928 j101_931

theorem j101_933 : Rect 2 34 26 27 55165 73553 :=
  horiz j101_925 j101_932

theorem j101_934 : Rect 2 34 26 27 36777 73553 :=
  horiz j101_918 j101_933

theorem j101_935 : Rect 2 34 26 27 1 73553 :=
  horiz j101_903 j101_934

theorem b101_26_27 : Done 2 34 [⟨26,27,73552,0⟩] :=
  one (R := 73552) j101_935

theorem b101_25_27 : Done 2 34 [⟨25,26,77921,0⟩,⟨26,27,73552,0⟩] :=
  join b101_25_26 b101_26_27

theorem j101_938 : Rect 2 34 27 28 1 2057 :=
  horiz r101_896 r101_897

theorem j101_939 : Rect 2 34 27 28 2057 4114 :=
  horiz r101_898 r101_899

theorem j101_940 : Rect 2 34 27 28 1 4114 :=
  horiz j101_938 j101_939

theorem j101_941 : Rect 2 34 27 28 4114 6171 :=
  horiz r101_900 r101_901

theorem j101_942 : Rect 2 34 27 28 6171 8228 :=
  horiz r101_902 r101_903

theorem j101_943 : Rect 2 34 27 28 4114 8228 :=
  horiz j101_941 j101_942

theorem j101_944 : Rect 2 34 27 28 1 8228 :=
  horiz j101_940 j101_943

theorem j101_945 : Rect 2 34 27 28 8228 10284 :=
  horiz r101_904 r101_905

theorem j101_946 : Rect 2 34 27 28 10284 12341 :=
  horiz r101_906 r101_907

theorem j101_947 : Rect 2 34 27 28 8228 12341 :=
  horiz j101_945 j101_946

theorem j101_948 : Rect 2 34 27 28 12341 14398 :=
  horiz r101_908 r101_909

theorem j101_949 : Rect 2 34 27 28 14398 16455 :=
  horiz r101_910 r101_911

theorem j101_950 : Rect 2 34 27 28 12341 16455 :=
  horiz j101_948 j101_949

theorem j101_951 : Rect 2 34 27 28 8228 16455 :=
  horiz j101_947 j101_950

theorem j101_952 : Rect 2 34 27 28 1 16455 :=
  horiz j101_944 j101_951

theorem j101_953 : Rect 2 34 27 28 16455 18511 :=
  horiz r101_912 r101_913

theorem j101_954 : Rect 2 34 27 28 18511 20568 :=
  horiz r101_914 r101_915

theorem j101_955 : Rect 2 34 27 28 16455 20568 :=
  horiz j101_953 j101_954

theorem j101_956 : Rect 2 34 27 28 20568 22625 :=
  horiz r101_916 r101_917

theorem j101_957 : Rect 2 34 27 28 22625 24682 :=
  horiz r101_918 r101_919

theorem j101_958 : Rect 2 34 27 28 20568 24682 :=
  horiz j101_956 j101_957

theorem j101_959 : Rect 2 34 27 28 16455 24682 :=
  horiz j101_955 j101_958

theorem j101_960 : Rect 2 34 27 28 24682 26738 :=
  horiz r101_920 r101_921

theorem j101_961 : Rect 2 34 27 28 26738 28795 :=
  horiz r101_922 r101_923

theorem j101_962 : Rect 2 34 27 28 24682 28795 :=
  horiz j101_960 j101_961

theorem j101_963 : Rect 2 34 27 28 28795 30852 :=
  horiz r101_924 r101_925

theorem j101_964 : Rect 2 34 27 28 30852 32909 :=
  horiz r101_926 r101_927

theorem j101_965 : Rect 2 34 27 28 28795 32909 :=
  horiz j101_963 j101_964

theorem j101_966 : Rect 2 34 27 28 24682 32909 :=
  horiz j101_962 j101_965

theorem j101_967 : Rect 2 34 27 28 16455 32909 :=
  horiz j101_959 j101_966

theorem j101_968 : Rect 2 34 27 28 1 32909 :=
  horiz j101_952 j101_967

theorem j101_969 : Rect 2 34 27 28 32909 34965 :=
  horiz r101_928 r101_929

theorem j101_970 : Rect 2 34 27 28 34965 37022 :=
  horiz r101_930 r101_931

theorem j101_971 : Rect 2 34 27 28 32909 37022 :=
  horiz j101_969 j101_970

theorem j101_972 : Rect 2 34 27 28 37022 39079 :=
  horiz r101_932 r101_933

theorem j101_973 : Rect 2 34 27 28 39079 41136 :=
  horiz r101_934 r101_935

theorem j101_974 : Rect 2 34 27 28 37022 41136 :=
  horiz j101_972 j101_973

theorem j101_975 : Rect 2 34 27 28 32909 41136 :=
  horiz j101_971 j101_974

theorem j101_976 : Rect 2 34 27 28 41136 43192 :=
  horiz r101_936 r101_937

theorem j101_977 : Rect 2 34 27 28 43192 45249 :=
  horiz r101_938 r101_939

theorem j101_978 : Rect 2 34 27 28 41136 45249 :=
  horiz j101_976 j101_977

theorem j101_979 : Rect 2 34 27 28 45249 47306 :=
  horiz r101_940 r101_941

theorem j101_980 : Rect 2 34 27 28 47306 49363 :=
  horiz r101_942 r101_943

theorem j101_981 : Rect 2 34 27 28 45249 49363 :=
  horiz j101_979 j101_980

theorem j101_982 : Rect 2 34 27 28 41136 49363 :=
  horiz j101_978 j101_981

theorem j101_983 : Rect 2 34 27 28 32909 49363 :=
  horiz j101_975 j101_982

theorem j101_984 : Rect 2 34 27 28 49363 51419 :=
  horiz r101_944 r101_945

theorem j101_985 : Rect 2 34 27 28 51419 53476 :=
  horiz r101_946 r101_947

theorem j101_986 : Rect 2 34 27 28 49363 53476 :=
  horiz j101_984 j101_985

theorem j101_987 : Rect 2 34 27 28 53476 55533 :=
  horiz r101_948 r101_949

theorem j101_988 : Rect 2 34 27 28 55533 57590 :=
  horiz r101_950 r101_951

theorem j101_989 : Rect 2 34 27 28 53476 57590 :=
  horiz j101_987 j101_988

theorem j101_990 : Rect 2 34 27 28 49363 57590 :=
  horiz j101_986 j101_989

theorem j101_991 : Rect 2 34 27 28 57590 59646 :=
  horiz r101_952 r101_953

theorem j101_992 : Rect 2 34 27 28 59646 61703 :=
  horiz r101_954 r101_955

theorem j101_993 : Rect 2 34 27 28 57590 61703 :=
  horiz j101_991 j101_992

theorem j101_994 : Rect 2 34 27 28 61703 63760 :=
  horiz r101_956 r101_957

theorem j101_995 : Rect 2 34 27 28 63760 65817 :=
  horiz r101_958 r101_959

theorem j101_996 : Rect 2 34 27 28 61703 65817 :=
  horiz j101_994 j101_995

theorem j101_997 : Rect 2 34 27 28 57590 65817 :=
  horiz j101_993 j101_996

theorem j101_998 : Rect 2 34 27 28 49363 65817 :=
  horiz j101_990 j101_997

theorem j101_999 : Rect 2 34 27 28 32909 65817 :=
  horiz j101_983 j101_998

theorem j101_1000 : Rect 2 34 27 28 1 65817 :=
  horiz j101_968 j101_999

theorem b101_27_28 : Done 2 34 [⟨27,28,65816,0⟩] :=
  one (R := 65816) j101_1000

theorem j101_1002 : Rect 2 34 28 29 1 1950 :=
  horiz r101_960 r101_961

theorem j101_1003 : Rect 2 34 28 29 1950 3899 :=
  horiz r101_962 r101_963

theorem j101_1004 : Rect 2 34 28 29 1 3899 :=
  horiz j101_1002 j101_1003

theorem j101_1005 : Rect 2 34 28 29 3899 5848 :=
  horiz r101_964 r101_965

theorem j101_1006 : Rect 2 34 28 29 5848 7798 :=
  horiz r101_966 r101_967

theorem j101_1007 : Rect 2 34 28 29 3899 7798 :=
  horiz j101_1005 j101_1006

theorem j101_1008 : Rect 2 34 28 29 1 7798 :=
  horiz j101_1004 j101_1007

theorem j101_1009 : Rect 2 34 28 29 7798 9747 :=
  horiz r101_968 r101_969

theorem j101_1010 : Rect 2 34 28 29 9747 11697 :=
  horiz r101_970 r101_971

theorem j101_1011 : Rect 2 34 28 29 7798 11697 :=
  horiz j101_1009 j101_1010

theorem j101_1012 : Rect 2 34 28 29 11697 13646 :=
  horiz r101_972 r101_973

theorem j101_1013 : Rect 2 34 28 29 13646 15596 :=
  horiz r101_974 r101_975

theorem j101_1014 : Rect 2 34 28 29 11697 15596 :=
  horiz j101_1012 j101_1013

theorem j101_1015 : Rect 2 34 28 29 7798 15596 :=
  horiz j101_1011 j101_1014

theorem j101_1016 : Rect 2 34 28 29 1 15596 :=
  horiz j101_1008 j101_1015

theorem j101_1017 : Rect 2 34 28 29 15596 17545 :=
  horiz r101_976 r101_977

theorem j101_1018 : Rect 2 34 28 29 17545 19495 :=
  horiz r101_978 r101_979

theorem j101_1019 : Rect 2 34 28 29 15596 19495 :=
  horiz j101_1017 j101_1018

theorem j101_1020 : Rect 2 34 28 29 19495 21444 :=
  horiz r101_980 r101_981

theorem j101_1021 : Rect 2 34 28 29 21444 23394 :=
  horiz r101_982 r101_983

theorem j101_1022 : Rect 2 34 28 29 19495 23394 :=
  horiz j101_1020 j101_1021

theorem j101_1023 : Rect 2 34 28 29 15596 23394 :=
  horiz j101_1019 j101_1022

theorem j101_1024 : Rect 2 34 28 29 23394 25343 :=
  horiz r101_984 r101_985

theorem j101_1025 : Rect 2 34 28 29 25343 27293 :=
  horiz r101_986 r101_987

theorem j101_1026 : Rect 2 34 28 29 23394 27293 :=
  horiz j101_1024 j101_1025

theorem j101_1027 : Rect 2 34 28 29 27293 29242 :=
  horiz r101_988 r101_989

theorem j101_1028 : Rect 2 34 28 29 29242 31192 :=
  horiz r101_990 r101_991

theorem j101_1029 : Rect 2 34 28 29 27293 31192 :=
  horiz j101_1027 j101_1028

theorem j101_1030 : Rect 2 34 28 29 23394 31192 :=
  horiz j101_1026 j101_1029

theorem j101_1031 : Rect 2 34 28 29 15596 31192 :=
  horiz j101_1023 j101_1030

theorem j101_1032 : Rect 2 34 28 29 1 31192 :=
  horiz j101_1016 j101_1031

theorem j101_1033 : Rect 2 34 28 29 31192 33141 :=
  horiz r101_992 r101_993

theorem j101_1034 : Rect 2 34 28 29 33141 35091 :=
  horiz r101_994 r101_995

theorem j101_1035 : Rect 2 34 28 29 31192 35091 :=
  horiz j101_1033 j101_1034

theorem j101_1036 : Rect 2 34 28 29 35091 37040 :=
  horiz r101_996 r101_997

theorem j101_1037 : Rect 2 34 28 29 37040 38990 :=
  horiz r101_998 r101_999

theorem j101_1038 : Rect 2 34 28 29 35091 38990 :=
  horiz j101_1036 j101_1037

theorem j101_1039 : Rect 2 34 28 29 31192 38990 :=
  horiz j101_1035 j101_1038

theorem j101_1040 : Rect 2 34 28 29 38990 40939 :=
  horiz r101_1000 r101_1001

theorem j101_1041 : Rect 2 34 28 29 40939 42889 :=
  horiz r101_1002 r101_1003

theorem j101_1042 : Rect 2 34 28 29 38990 42889 :=
  horiz j101_1040 j101_1041

theorem j101_1043 : Rect 2 34 28 29 42889 44838 :=
  horiz r101_1004 r101_1005

theorem j101_1044 : Rect 2 34 28 29 44838 46788 :=
  horiz r101_1006 r101_1007

theorem j101_1045 : Rect 2 34 28 29 42889 46788 :=
  horiz j101_1043 j101_1044

theorem j101_1046 : Rect 2 34 28 29 38990 46788 :=
  horiz j101_1042 j101_1045

theorem j101_1047 : Rect 2 34 28 29 31192 46788 :=
  horiz j101_1039 j101_1046

theorem j101_1048 : Rect 2 34 28 29 46788 48737 :=
  horiz r101_1008 r101_1009

theorem j101_1049 : Rect 2 34 28 29 48737 50687 :=
  horiz r101_1010 r101_1011

theorem j101_1050 : Rect 2 34 28 29 46788 50687 :=
  horiz j101_1048 j101_1049

theorem j101_1051 : Rect 2 34 28 29 50687 52636 :=
  horiz r101_1012 r101_1013

theorem j101_1052 : Rect 2 34 28 29 52636 54586 :=
  horiz r101_1014 r101_1015

theorem j101_1053 : Rect 2 34 28 29 50687 54586 :=
  horiz j101_1051 j101_1052

theorem j101_1054 : Rect 2 34 28 29 46788 54586 :=
  horiz j101_1050 j101_1053

theorem j101_1055 : Rect 2 34 28 29 54586 56535 :=
  horiz r101_1016 r101_1017

theorem j101_1056 : Rect 2 34 28 29 56535 58485 :=
  horiz r101_1018 r101_1019

theorem j101_1057 : Rect 2 34 28 29 54586 58485 :=
  horiz j101_1055 j101_1056

theorem j101_1058 : Rect 2 34 28 29 58485 60434 :=
  horiz r101_1020 r101_1021

theorem j101_1059 : Rect 2 34 28 29 60434 62384 :=
  horiz r101_1022 r101_1023

theorem j101_1060 : Rect 2 34 28 29 58485 62384 :=
  horiz j101_1058 j101_1059

theorem j101_1061 : Rect 2 34 28 29 54586 62384 :=
  horiz j101_1057 j101_1060

theorem j101_1062 : Rect 2 34 28 29 46788 62384 :=
  horiz j101_1054 j101_1061

theorem j101_1063 : Rect 2 34 28 29 31192 62384 :=
  horiz j101_1047 j101_1062

theorem j101_1064 : Rect 2 34 28 29 1 62384 :=
  horiz j101_1032 j101_1063

theorem b101_28_29 : Done 2 34 [⟨28,29,62383,0⟩] :=
  one (R := 62383) j101_1064

theorem b101_27_29 : Done 2 34 [⟨27,28,65816,0⟩,⟨28,29,62383,0⟩] :=
  join b101_27_28 b101_28_29

theorem b101_25_29 : Done 2 34 [⟨25,26,77921,0⟩,⟨26,27,73552,0⟩,⟨27,28,65816,0⟩,⟨28,29,62383,0⟩] :=
  join b101_25_27 b101_27_29

theorem j101_1068 : Rect 2 34 29 30 1 1758 :=
  horiz r101_1024 r101_1025

theorem j101_1069 : Rect 2 34 29 30 1758 3516 :=
  horiz r101_1026 r101_1027

theorem j101_1070 : Rect 2 34 29 30 1 3516 :=
  horiz j101_1068 j101_1069

theorem j101_1071 : Rect 2 34 29 30 3516 5274 :=
  horiz r101_1028 r101_1029

theorem j101_1072 : Rect 2 34 29 30 5274 7032 :=
  horiz r101_1030 r101_1031

theorem j101_1073 : Rect 2 34 29 30 3516 7032 :=
  horiz j101_1071 j101_1072

theorem j101_1074 : Rect 2 34 29 30 1 7032 :=
  horiz j101_1070 j101_1073

theorem j101_1075 : Rect 2 34 29 30 7032 8789 :=
  horiz r101_1032 r101_1033

theorem j101_1076 : Rect 2 34 29 30 8789 10547 :=
  horiz r101_1034 r101_1035

theorem j101_1077 : Rect 2 34 29 30 7032 10547 :=
  horiz j101_1075 j101_1076

theorem j101_1078 : Rect 2 34 29 30 10547 12305 :=
  horiz r101_1036 r101_1037

theorem j101_1079 : Rect 2 34 29 30 12305 14063 :=
  horiz r101_1038 r101_1039

theorem j101_1080 : Rect 2 34 29 30 10547 14063 :=
  horiz j101_1078 j101_1079

theorem j101_1081 : Rect 2 34 29 30 7032 14063 :=
  horiz j101_1077 j101_1080

theorem j101_1082 : Rect 2 34 29 30 1 14063 :=
  horiz j101_1074 j101_1081

theorem j101_1083 : Rect 2 34 29 30 14063 15820 :=
  horiz r101_1040 r101_1041

theorem j101_1084 : Rect 2 34 29 30 15820 17578 :=
  horiz r101_1042 r101_1043

theorem j101_1085 : Rect 2 34 29 30 14063 17578 :=
  horiz j101_1083 j101_1084

theorem j101_1086 : Rect 2 34 29 30 17578 19336 :=
  horiz r101_1044 r101_1045

theorem j101_1087 : Rect 2 34 29 30 19336 21094 :=
  horiz r101_1046 r101_1047

theorem j101_1088 : Rect 2 34 29 30 17578 21094 :=
  horiz j101_1086 j101_1087

theorem j101_1089 : Rect 2 34 29 30 14063 21094 :=
  horiz j101_1085 j101_1088

theorem j101_1090 : Rect 2 34 29 30 21094 22852 :=
  horiz r101_1048 r101_1049

theorem j101_1091 : Rect 2 34 29 30 22852 24610 :=
  horiz r101_1050 r101_1051

theorem j101_1092 : Rect 2 34 29 30 21094 24610 :=
  horiz j101_1090 j101_1091

theorem j101_1093 : Rect 2 34 29 30 24610 26368 :=
  horiz r101_1052 r101_1053

theorem j101_1094 : Rect 2 34 29 30 26368 28126 :=
  horiz r101_1054 r101_1055

theorem j101_1095 : Rect 2 34 29 30 24610 28126 :=
  horiz j101_1093 j101_1094

theorem j101_1096 : Rect 2 34 29 30 21094 28126 :=
  horiz j101_1092 j101_1095

theorem j101_1097 : Rect 2 34 29 30 14063 28126 :=
  horiz j101_1089 j101_1096

theorem j101_1098 : Rect 2 34 29 30 1 28126 :=
  horiz j101_1082 j101_1097

theorem j101_1099 : Rect 2 34 29 30 28126 29883 :=
  horiz r101_1056 r101_1057

theorem j101_1100 : Rect 2 34 29 30 29883 31641 :=
  horiz r101_1058 r101_1059

theorem j101_1101 : Rect 2 34 29 30 28126 31641 :=
  horiz j101_1099 j101_1100

theorem j101_1102 : Rect 2 34 29 30 31641 33399 :=
  horiz r101_1060 r101_1061

theorem j101_1103 : Rect 2 34 29 30 33399 35157 :=
  horiz r101_1062 r101_1063

theorem j101_1104 : Rect 2 34 29 30 31641 35157 :=
  horiz j101_1102 j101_1103

theorem j101_1105 : Rect 2 34 29 30 28126 35157 :=
  horiz j101_1101 j101_1104

theorem j101_1106 : Rect 2 34 29 30 35157 36915 :=
  horiz r101_1064 r101_1065

theorem j101_1107 : Rect 2 34 29 30 36915 38673 :=
  horiz r101_1066 r101_1067

theorem j101_1108 : Rect 2 34 29 30 35157 38673 :=
  horiz j101_1106 j101_1107

theorem j101_1109 : Rect 2 34 29 30 38673 40431 :=
  horiz r101_1068 r101_1069

theorem j101_1110 : Rect 2 34 29 30 40431 42189 :=
  horiz r101_1070 r101_1071

theorem j101_1111 : Rect 2 34 29 30 38673 42189 :=
  horiz j101_1109 j101_1110

theorem j101_1112 : Rect 2 34 29 30 35157 42189 :=
  horiz j101_1108 j101_1111

theorem j101_1113 : Rect 2 34 29 30 28126 42189 :=
  horiz j101_1105 j101_1112

theorem j101_1114 : Rect 2 34 29 30 42189 43946 :=
  horiz r101_1072 r101_1073

theorem j101_1115 : Rect 2 34 29 30 43946 45704 :=
  horiz r101_1074 r101_1075

theorem j101_1116 : Rect 2 34 29 30 42189 45704 :=
  horiz j101_1114 j101_1115

theorem j101_1117 : Rect 2 34 29 30 45704 47462 :=
  horiz r101_1076 r101_1077

theorem j101_1118 : Rect 2 34 29 30 47462 49220 :=
  horiz r101_1078 r101_1079

theorem j101_1119 : Rect 2 34 29 30 45704 49220 :=
  horiz j101_1117 j101_1118

theorem j101_1120 : Rect 2 34 29 30 42189 49220 :=
  horiz j101_1116 j101_1119

theorem j101_1121 : Rect 2 34 29 30 49220 50978 :=
  horiz r101_1080 r101_1081

theorem j101_1122 : Rect 2 34 29 30 50978 52736 :=
  horiz r101_1082 r101_1083

theorem j101_1123 : Rect 2 34 29 30 49220 52736 :=
  horiz j101_1121 j101_1122

theorem j101_1124 : Rect 2 34 29 30 52736 54494 :=
  horiz r101_1084 r101_1085

theorem j101_1125 : Rect 2 34 29 30 54494 56252 :=
  horiz r101_1086 r101_1087

theorem j101_1126 : Rect 2 34 29 30 52736 56252 :=
  horiz j101_1124 j101_1125

theorem j101_1127 : Rect 2 34 29 30 49220 56252 :=
  horiz j101_1123 j101_1126

theorem j101_1128 : Rect 2 34 29 30 42189 56252 :=
  horiz j101_1120 j101_1127

theorem j101_1129 : Rect 2 34 29 30 28126 56252 :=
  horiz j101_1113 j101_1128

theorem j101_1130 : Rect 2 34 29 30 1 56252 :=
  horiz j101_1098 j101_1129

theorem b101_29_30 : Done 2 34 [⟨29,30,56251,0⟩] :=
  one (R := 56251) j101_1130

theorem j101_1132 : Rect 2 34 30 31 1 1673 :=
  horiz r101_1088 r101_1089

theorem j101_1133 : Rect 2 34 30 31 1673 3345 :=
  horiz r101_1090 r101_1091

theorem j101_1134 : Rect 2 34 30 31 1 3345 :=
  horiz j101_1132 j101_1133

theorem j101_1135 : Rect 2 34 30 31 3345 5017 :=
  horiz r101_1092 r101_1093

theorem j101_1136 : Rect 2 34 30 31 5017 6689 :=
  horiz r101_1094 r101_1095

theorem j101_1137 : Rect 2 34 30 31 3345 6689 :=
  horiz j101_1135 j101_1136

theorem j101_1138 : Rect 2 34 30 31 1 6689 :=
  horiz j101_1134 j101_1137

theorem j101_1139 : Rect 2 34 30 31 6689 8361 :=
  horiz r101_1096 r101_1097

theorem j101_1140 : Rect 2 34 30 31 8361 10033 :=
  horiz r101_1098 r101_1099

theorem j101_1141 : Rect 2 34 30 31 6689 10033 :=
  horiz j101_1139 j101_1140

theorem j101_1142 : Rect 2 34 30 31 10033 11705 :=
  horiz r101_1100 r101_1101

theorem j101_1143 : Rect 2 34 30 31 11705 13377 :=
  horiz r101_1102 r101_1103

theorem j101_1144 : Rect 2 34 30 31 10033 13377 :=
  horiz j101_1142 j101_1143

theorem j101_1145 : Rect 2 34 30 31 6689 13377 :=
  horiz j101_1141 j101_1144

theorem j101_1146 : Rect 2 34 30 31 1 13377 :=
  horiz j101_1138 j101_1145

theorem j101_1147 : Rect 2 34 30 31 13377 15049 :=
  horiz r101_1104 r101_1105

theorem j101_1148 : Rect 2 34 30 31 15049 16721 :=
  horiz r101_1106 r101_1107

theorem j101_1149 : Rect 2 34 30 31 13377 16721 :=
  horiz j101_1147 j101_1148

theorem j101_1150 : Rect 2 34 30 31 16721 18393 :=
  horiz r101_1108 r101_1109

theorem j101_1151 : Rect 2 34 30 31 18393 20065 :=
  horiz r101_1110 r101_1111

theorem j101_1152 : Rect 2 34 30 31 16721 20065 :=
  horiz j101_1150 j101_1151

theorem j101_1153 : Rect 2 34 30 31 13377 20065 :=
  horiz j101_1149 j101_1152

theorem j101_1154 : Rect 2 34 30 31 20065 21737 :=
  horiz r101_1112 r101_1113

theorem j101_1155 : Rect 2 34 30 31 21737 23409 :=
  horiz r101_1114 r101_1115

theorem j101_1156 : Rect 2 34 30 31 20065 23409 :=
  horiz j101_1154 j101_1155

theorem j101_1157 : Rect 2 34 30 31 23409 25081 :=
  horiz r101_1116 r101_1117

theorem j101_1158 : Rect 2 34 30 31 25081 26754 :=
  horiz r101_1118 r101_1119

theorem j101_1159 : Rect 2 34 30 31 23409 26754 :=
  horiz j101_1157 j101_1158

theorem j101_1160 : Rect 2 34 30 31 20065 26754 :=
  horiz j101_1156 j101_1159

theorem j101_1161 : Rect 2 34 30 31 13377 26754 :=
  horiz j101_1153 j101_1160

theorem j101_1162 : Rect 2 34 30 31 1 26754 :=
  horiz j101_1146 j101_1161

theorem j101_1163 : Rect 2 34 30 31 26754 28426 :=
  horiz r101_1120 r101_1121

theorem j101_1164 : Rect 2 34 30 31 28426 30098 :=
  horiz r101_1122 r101_1123

theorem j101_1165 : Rect 2 34 30 31 26754 30098 :=
  horiz j101_1163 j101_1164

theorem j101_1166 : Rect 2 34 30 31 30098 31770 :=
  horiz r101_1124 r101_1125

theorem j101_1167 : Rect 2 34 30 31 31770 33442 :=
  horiz r101_1126 r101_1127

theorem j101_1168 : Rect 2 34 30 31 30098 33442 :=
  horiz j101_1166 j101_1167

theorem j101_1169 : Rect 2 34 30 31 26754 33442 :=
  horiz j101_1165 j101_1168

theorem j101_1170 : Rect 2 34 30 31 33442 35114 :=
  horiz r101_1128 r101_1129

theorem j101_1171 : Rect 2 34 30 31 35114 36786 :=
  horiz r101_1130 r101_1131

theorem j101_1172 : Rect 2 34 30 31 33442 36786 :=
  horiz j101_1170 j101_1171

theorem j101_1173 : Rect 2 34 30 31 36786 38458 :=
  horiz r101_1132 r101_1133

theorem j101_1174 : Rect 2 34 30 31 38458 40131 :=
  horiz r101_1134 r101_1135

theorem j101_1175 : Rect 2 34 30 31 36786 40131 :=
  horiz j101_1173 j101_1174

theorem j101_1176 : Rect 2 34 30 31 33442 40131 :=
  horiz j101_1172 j101_1175

theorem j101_1177 : Rect 2 34 30 31 26754 40131 :=
  horiz j101_1169 j101_1176

theorem j101_1178 : Rect 2 34 30 31 40131 41803 :=
  horiz r101_1136 r101_1137

theorem j101_1179 : Rect 2 34 30 31 41803 43475 :=
  horiz r101_1138 r101_1139

theorem j101_1180 : Rect 2 34 30 31 40131 43475 :=
  horiz j101_1178 j101_1179

theorem j101_1181 : Rect 2 34 30 31 43475 45147 :=
  horiz r101_1140 r101_1141

theorem j101_1182 : Rect 2 34 30 31 45147 46819 :=
  horiz r101_1142 r101_1143

theorem j101_1183 : Rect 2 34 30 31 43475 46819 :=
  horiz j101_1181 j101_1182

theorem j101_1184 : Rect 2 34 30 31 40131 46819 :=
  horiz j101_1180 j101_1183

theorem j101_1185 : Rect 2 34 30 31 46819 48491 :=
  horiz r101_1144 r101_1145

theorem j101_1186 : Rect 2 34 30 31 48491 50163 :=
  horiz r101_1146 r101_1147

theorem j101_1187 : Rect 2 34 30 31 46819 50163 :=
  horiz j101_1185 j101_1186

theorem j101_1188 : Rect 2 34 30 31 50163 51835 :=
  horiz r101_1148 r101_1149

theorem j101_1189 : Rect 2 34 30 31 51835 53508 :=
  horiz r101_1150 r101_1151

theorem j101_1190 : Rect 2 34 30 31 50163 53508 :=
  horiz j101_1188 j101_1189

theorem j101_1191 : Rect 2 34 30 31 46819 53508 :=
  horiz j101_1187 j101_1190

theorem j101_1192 : Rect 2 34 30 31 40131 53508 :=
  horiz j101_1184 j101_1191

theorem j101_1193 : Rect 2 34 30 31 26754 53508 :=
  horiz j101_1177 j101_1192

theorem j101_1194 : Rect 2 34 30 31 1 53508 :=
  horiz j101_1162 j101_1193

theorem b101_30_31 : Done 2 34 [⟨30,31,53507,0⟩] :=
  one (R := 53507) j101_1194

theorem b101_29_31 : Done 2 34 [⟨29,30,56251,0⟩,⟨30,31,53507,0⟩] :=
  join b101_29_30 b101_30_31

theorem j101_1197 : Rect 2 34 31 32 1 3036 :=
  horiz r101_1152 r101_1153

theorem j101_1198 : Rect 2 34 31 32 3036 6072 :=
  horiz r101_1154 r101_1155

theorem j101_1199 : Rect 2 34 31 32 1 6072 :=
  horiz j101_1197 j101_1198

theorem j101_1200 : Rect 2 34 31 32 6072 9107 :=
  horiz r101_1156 r101_1157

theorem j101_1201 : Rect 2 34 31 32 9107 12143 :=
  horiz r101_1158 r101_1159

theorem j101_1202 : Rect 2 34 31 32 6072 12143 :=
  horiz j101_1200 j101_1201

theorem j101_1203 : Rect 2 34 31 32 1 12143 :=
  horiz j101_1199 j101_1202

theorem j101_1204 : Rect 2 34 31 32 12143 15178 :=
  horiz r101_1160 r101_1161

theorem j101_1205 : Rect 2 34 31 32 15178 18214 :=
  horiz r101_1162 r101_1163

theorem j101_1206 : Rect 2 34 31 32 12143 18214 :=
  horiz j101_1204 j101_1205

theorem j101_1207 : Rect 2 34 31 32 18214 21250 :=
  horiz r101_1164 r101_1165

theorem j101_1208 : Rect 2 34 31 32 21250 24286 :=
  horiz r101_1166 r101_1167

theorem j101_1209 : Rect 2 34 31 32 18214 24286 :=
  horiz j101_1207 j101_1208

theorem j101_1210 : Rect 2 34 31 32 12143 24286 :=
  horiz j101_1206 j101_1209

theorem j101_1211 : Rect 2 34 31 32 1 24286 :=
  horiz j101_1203 j101_1210

theorem j101_1212 : Rect 2 34 31 32 24286 27321 :=
  horiz r101_1168 r101_1169

theorem j101_1213 : Rect 2 34 31 32 27321 30357 :=
  horiz r101_1170 r101_1171

theorem j101_1214 : Rect 2 34 31 32 24286 30357 :=
  horiz j101_1212 j101_1213

theorem j101_1215 : Rect 2 34 31 32 30357 33393 :=
  horiz r101_1172 r101_1173

theorem j101_1216 : Rect 2 34 31 32 33393 36429 :=
  horiz r101_1174 r101_1175

theorem j101_1217 : Rect 2 34 31 32 30357 36429 :=
  horiz j101_1215 j101_1216

theorem j101_1218 : Rect 2 34 31 32 24286 36429 :=
  horiz j101_1214 j101_1217

theorem j101_1219 : Rect 2 34 31 32 36429 39464 :=
  horiz r101_1176 r101_1177

theorem j101_1220 : Rect 2 34 31 32 39464 42500 :=
  horiz r101_1178 r101_1179

theorem j101_1221 : Rect 2 34 31 32 36429 42500 :=
  horiz j101_1219 j101_1220

theorem j101_1222 : Rect 2 34 31 32 42500 45536 :=
  horiz r101_1180 r101_1181

theorem j101_1223 : Rect 2 34 31 32 45536 48572 :=
  horiz r101_1182 r101_1183

theorem j101_1224 : Rect 2 34 31 32 42500 48572 :=
  horiz j101_1222 j101_1223

theorem j101_1225 : Rect 2 34 31 32 36429 48572 :=
  horiz j101_1221 j101_1224

theorem j101_1226 : Rect 2 34 31 32 24286 48572 :=
  horiz j101_1218 j101_1225

theorem j101_1227 : Rect 2 34 31 32 1 48572 :=
  horiz j101_1211 j101_1226

theorem b101_31_32 : Done 2 34 [⟨31,32,48571,0⟩] :=
  one (R := 48571) j101_1227

theorem j101_1229 : Rect 2 34 32 33 1 2897 :=
  horiz r101_1184 r101_1185

theorem j101_1230 : Rect 2 34 32 33 2897 5794 :=
  horiz r101_1186 r101_1187

theorem j101_1231 : Rect 2 34 32 33 1 5794 :=
  horiz j101_1229 j101_1230

theorem j101_1232 : Rect 2 34 32 33 5794 8690 :=
  horiz r101_1188 r101_1189

theorem j101_1233 : Rect 2 34 32 33 8690 11587 :=
  horiz r101_1190 r101_1191

theorem j101_1234 : Rect 2 34 32 33 5794 11587 :=
  horiz j101_1232 j101_1233

theorem j101_1235 : Rect 2 34 32 33 1 11587 :=
  horiz j101_1231 j101_1234

theorem j101_1236 : Rect 2 34 32 33 11587 14483 :=
  horiz r101_1192 r101_1193

theorem j101_1237 : Rect 2 34 32 33 14483 17380 :=
  horiz r101_1194 r101_1195

theorem j101_1238 : Rect 2 34 32 33 11587 17380 :=
  horiz j101_1236 j101_1237

theorem j101_1239 : Rect 2 34 32 33 17380 20277 :=
  horiz r101_1196 r101_1197

theorem j101_1240 : Rect 2 34 32 33 20277 23174 :=
  horiz r101_1198 r101_1199

theorem j101_1241 : Rect 2 34 32 33 17380 23174 :=
  horiz j101_1239 j101_1240

theorem j101_1242 : Rect 2 34 32 33 11587 23174 :=
  horiz j101_1238 j101_1241

theorem j101_1243 : Rect 2 34 32 33 1 23174 :=
  horiz j101_1235 j101_1242

theorem j101_1244 : Rect 2 34 32 33 23174 26070 :=
  horiz r101_1200 r101_1201

theorem j101_1245 : Rect 2 34 32 33 26070 28967 :=
  horiz r101_1202 r101_1203

theorem j101_1246 : Rect 2 34 32 33 23174 28967 :=
  horiz j101_1244 j101_1245

theorem j101_1247 : Rect 2 34 32 33 28967 31864 :=
  horiz r101_1204 r101_1205

theorem j101_1248 : Rect 2 34 32 33 31864 34761 :=
  horiz r101_1206 r101_1207

theorem j101_1249 : Rect 2 34 32 33 28967 34761 :=
  horiz j101_1247 j101_1248

theorem j101_1250 : Rect 2 34 32 33 23174 34761 :=
  horiz j101_1246 j101_1249

theorem j101_1251 : Rect 2 34 32 33 34761 37657 :=
  horiz r101_1208 r101_1209

theorem j101_1252 : Rect 2 34 32 33 37657 40554 :=
  horiz r101_1210 r101_1211

theorem j101_1253 : Rect 2 34 32 33 34761 40554 :=
  horiz j101_1251 j101_1252

theorem j101_1254 : Rect 2 34 32 33 40554 43451 :=
  horiz r101_1212 r101_1213

theorem j101_1255 : Rect 2 34 32 33 43451 46348 :=
  horiz r101_1214 r101_1215

theorem j101_1256 : Rect 2 34 32 33 40554 46348 :=
  horiz j101_1254 j101_1255

theorem j101_1257 : Rect 2 34 32 33 34761 46348 :=
  horiz j101_1253 j101_1256

theorem j101_1258 : Rect 2 34 32 33 23174 46348 :=
  horiz j101_1250 j101_1257

theorem j101_1259 : Rect 2 34 32 33 1 46348 :=
  horiz j101_1243 j101_1258

theorem b101_32_33 : Done 2 34 [⟨32,33,46347,0⟩] :=
  one (R := 46347) j101_1259

theorem j101_1261 : Rect 2 34 33 34 1 2645 :=
  horiz r101_1216 r101_1217

theorem j101_1262 : Rect 2 34 33 34 2645 5290 :=
  horiz r101_1218 r101_1219

theorem j101_1263 : Rect 2 34 33 34 1 5290 :=
  horiz j101_1261 j101_1262

theorem j101_1264 : Rect 2 34 33 34 5290 7935 :=
  horiz r101_1220 r101_1221

theorem j101_1265 : Rect 2 34 33 34 7935 10580 :=
  horiz r101_1222 r101_1223

theorem j101_1266 : Rect 2 34 33 34 5290 10580 :=
  horiz j101_1264 j101_1265

theorem j101_1267 : Rect 2 34 33 34 1 10580 :=
  horiz j101_1263 j101_1266

theorem j101_1268 : Rect 2 34 33 34 10580 13225 :=
  horiz r101_1224 r101_1225

theorem j101_1269 : Rect 2 34 33 34 13225 15870 :=
  horiz r101_1226 r101_1227

theorem j101_1270 : Rect 2 34 33 34 10580 15870 :=
  horiz j101_1268 j101_1269

theorem j101_1271 : Rect 2 34 33 34 15870 18515 :=
  horiz r101_1228 r101_1229

theorem j101_1272 : Rect 2 34 33 34 18515 21160 :=
  horiz r101_1230 r101_1231

theorem j101_1273 : Rect 2 34 33 34 15870 21160 :=
  horiz j101_1271 j101_1272

theorem j101_1274 : Rect 2 34 33 34 10580 21160 :=
  horiz j101_1270 j101_1273

theorem j101_1275 : Rect 2 34 33 34 1 21160 :=
  horiz j101_1267 j101_1274

theorem j101_1276 : Rect 2 34 33 34 21160 23805 :=
  horiz r101_1232 r101_1233

theorem j101_1277 : Rect 2 34 33 34 23805 26450 :=
  horiz r101_1234 r101_1235

theorem j101_1278 : Rect 2 34 33 34 21160 26450 :=
  horiz j101_1276 j101_1277

theorem j101_1279 : Rect 2 34 33 34 26450 29095 :=
  horiz r101_1236 r101_1237

theorem j101_1280 : Rect 2 34 33 34 29095 31740 :=
  horiz r101_1238 r101_1239

theorem j101_1281 : Rect 2 34 33 34 26450 31740 :=
  horiz j101_1279 j101_1280

theorem j101_1282 : Rect 2 34 33 34 21160 31740 :=
  horiz j101_1278 j101_1281

theorem j101_1283 : Rect 2 34 33 34 31740 34385 :=
  horiz r101_1240 r101_1241

theorem j101_1284 : Rect 2 34 33 34 34385 37030 :=
  horiz r101_1242 r101_1243

theorem j101_1285 : Rect 2 34 33 34 31740 37030 :=
  horiz j101_1283 j101_1284

theorem j101_1286 : Rect 2 34 33 34 37030 39675 :=
  horiz r101_1244 r101_1245

theorem j101_1287 : Rect 2 34 33 34 39675 42320 :=
  horiz r101_1246 r101_1247

theorem j101_1288 : Rect 2 34 33 34 37030 42320 :=
  horiz j101_1286 j101_1287

theorem j101_1289 : Rect 2 34 33 34 31740 42320 :=
  horiz j101_1285 j101_1288

theorem j101_1290 : Rect 2 34 33 34 21160 42320 :=
  horiz j101_1282 j101_1289

theorem j101_1291 : Rect 2 34 33 34 1 42320 :=
  horiz j101_1275 j101_1290

theorem b101_33_34 : Done 2 34 [⟨33,34,42319,0⟩] :=
  one (R := 42319) j101_1291

theorem b101_32_34 : Done 2 34 [⟨32,33,46347,0⟩,⟨33,34,42319,0⟩] :=
  join b101_32_33 b101_33_34

theorem b101_31_34 : Done 2 34 [⟨31,32,48571,0⟩,⟨32,33,46347,0⟩,⟨33,34,42319,0⟩] :=
  join b101_31_32 b101_32_34

theorem b101_29_34 : Done 2 34 [⟨29,30,56251,0⟩,⟨30,31,53507,0⟩,⟨31,32,48571,0⟩,⟨32,33,46347,0⟩,⟨33,34,42319,0⟩] :=
  join b101_29_31 b101_31_34

theorem b101_25_34 : Done 2 34 [⟨25,26,77921,0⟩,⟨26,27,73552,0⟩,⟨27,28,65816,0⟩,⟨28,29,62383,0⟩,⟨29,30,56251,0⟩,⟨30,31,53507,0⟩,⟨31,32,48571,0⟩,⟨32,33,46347,0⟩,⟨33,34,42319,0⟩] :=
  join b101_25_29 b101_29_34

theorem b101_17_34 : Done 2 34 [⟨17,18,180567,213326⟩,⟨18,19,166128,0⟩,⟨19,20,141854,0⟩,⟨20,21,131603,0⟩,⟨21,22,114078,0⟩,⟨22,23,106559,0⟩,⟨23,24,93525,0⟩,⟨24,25,87858,0⟩,⟨25,26,77921,0⟩,⟨26,27,73552,0⟩,⟨27,28,65816,0⟩,⟨28,29,62383,0⟩,⟨29,30,56251,0⟩,⟨30,31,53507,0⟩,⟨31,32,48571,0⟩,⟨32,33,46347,0⟩,⟨33,34,42319,0⟩] :=
  join b101_17_25 b101_25_34

theorem b101_0_34 : Done 2 34 [⟨0,1,1368549052,1553043⟩,⟨1,2,36608156,694542⟩,⟨2,3,17170770,586995⟩,⟨3,4,6210503,468260⟩,⟨4,5,4264693,430736⟩,⟨5,6,2332116,376668⟩,⟨6,7,1815786,356292⟩,⟨7,8,1181334,323831⟩,⟨8,9,979253,310608⟩,⟨9,10,701237,288392⟩,⟨10,11,603526,278934⟩,⟨11,12,459311,262512⟩,⟨12,13,405327,255318⟩,⟨13,14,321733,242544⟩,⟨14,15,289038,236836⟩,⟨15,16,236613,226534⟩,⟨16,17,215436,221863⟩,⟨17,18,180567,213326⟩,⟨18,19,166128,0⟩,⟨19,20,141854,0⟩,⟨20,21,131603,0⟩,⟨21,22,114078,0⟩,⟨22,23,106559,0⟩,⟨23,24,93525,0⟩,⟨24,25,87858,0⟩,⟨25,26,77921,0⟩,⟨26,27,73552,0⟩,⟨27,28,65816,0⟩,⟨28,29,62383,0⟩,⟨29,30,56251,0⟩,⟨30,31,53507,0⟩,⟨31,32,48571,0⟩,⟨32,33,46347,0⟩,⟨33,34,42319,0⟩] :=
  join b101_0_17 b101_17_34

theorem j101_1299 : Rect 2 34 34 35 1 2531 :=
  horiz r101_1248 r101_1249

theorem j101_1300 : Rect 2 34 34 35 2531 5062 :=
  horiz r101_1250 r101_1251

theorem j101_1301 : Rect 2 34 34 35 1 5062 :=
  horiz j101_1299 j101_1300

theorem j101_1302 : Rect 2 34 34 35 5062 7593 :=
  horiz r101_1252 r101_1253

theorem j101_1303 : Rect 2 34 34 35 7593 10124 :=
  horiz r101_1254 r101_1255

theorem j101_1304 : Rect 2 34 34 35 5062 10124 :=
  horiz j101_1302 j101_1303

theorem j101_1305 : Rect 2 34 34 35 1 10124 :=
  horiz j101_1301 j101_1304

theorem j101_1306 : Rect 2 34 34 35 10124 12654 :=
  horiz r101_1256 r101_1257

theorem j101_1307 : Rect 2 34 34 35 12654 15185 :=
  horiz r101_1258 r101_1259

theorem j101_1308 : Rect 2 34 34 35 10124 15185 :=
  horiz j101_1306 j101_1307

theorem j101_1309 : Rect 2 34 34 35 15185 17716 :=
  horiz r101_1260 r101_1261

theorem j101_1310 : Rect 2 34 34 35 17716 20247 :=
  horiz r101_1262 r101_1263

theorem j101_1311 : Rect 2 34 34 35 15185 20247 :=
  horiz j101_1309 j101_1310

theorem j101_1312 : Rect 2 34 34 35 10124 20247 :=
  horiz j101_1308 j101_1311

theorem j101_1313 : Rect 2 34 34 35 1 20247 :=
  horiz j101_1305 j101_1312

theorem j101_1314 : Rect 2 34 34 35 20247 22777 :=
  horiz r101_1264 r101_1265

theorem j101_1315 : Rect 2 34 34 35 22777 25308 :=
  horiz r101_1266 r101_1267

theorem j101_1316 : Rect 2 34 34 35 20247 25308 :=
  horiz j101_1314 j101_1315

theorem j101_1317 : Rect 2 34 34 35 25308 27839 :=
  horiz r101_1268 r101_1269

theorem j101_1318 : Rect 2 34 34 35 27839 30370 :=
  horiz r101_1270 r101_1271

theorem j101_1319 : Rect 2 34 34 35 25308 30370 :=
  horiz j101_1317 j101_1318

theorem j101_1320 : Rect 2 34 34 35 20247 30370 :=
  horiz j101_1316 j101_1319

theorem j101_1321 : Rect 2 34 34 35 30370 32900 :=
  horiz r101_1272 r101_1273

theorem j101_1322 : Rect 2 34 34 35 32900 35431 :=
  horiz r101_1274 r101_1275

theorem j101_1323 : Rect 2 34 34 35 30370 35431 :=
  horiz j101_1321 j101_1322

theorem j101_1324 : Rect 2 34 34 35 35431 37962 :=
  horiz r101_1276 r101_1277

theorem j101_1325 : Rect 2 34 34 35 37962 40493 :=
  horiz r101_1278 r101_1279

theorem j101_1326 : Rect 2 34 34 35 35431 40493 :=
  horiz j101_1324 j101_1325

theorem j101_1327 : Rect 2 34 34 35 30370 40493 :=
  horiz j101_1323 j101_1326

theorem j101_1328 : Rect 2 34 34 35 20247 40493 :=
  horiz j101_1320 j101_1327

theorem j101_1329 : Rect 2 34 34 35 1 40493 :=
  horiz j101_1313 j101_1328

theorem b101_34_35 : Done 2 34 [⟨34,35,40492,0⟩] :=
  one (R := 40492) j101_1329

theorem j101_1331 : Rect 2 34 35 36 1 2323 :=
  horiz r101_1280 r101_1281

theorem j101_1332 : Rect 2 34 35 36 2323 4646 :=
  horiz r101_1282 r101_1283

theorem j101_1333 : Rect 2 34 35 36 1 4646 :=
  horiz j101_1331 j101_1332

theorem j101_1334 : Rect 2 34 35 36 4646 6969 :=
  horiz r101_1284 r101_1285

theorem j101_1335 : Rect 2 34 35 36 6969 9292 :=
  horiz r101_1286 r101_1287

theorem j101_1336 : Rect 2 34 35 36 4646 9292 :=
  horiz j101_1334 j101_1335

theorem j101_1337 : Rect 2 34 35 36 1 9292 :=
  horiz j101_1333 j101_1336

theorem j101_1338 : Rect 2 34 35 36 9292 11615 :=
  horiz r101_1288 r101_1289

theorem j101_1339 : Rect 2 34 35 36 11615 13938 :=
  horiz r101_1290 r101_1291

theorem j101_1340 : Rect 2 34 35 36 9292 13938 :=
  horiz j101_1338 j101_1339

theorem j101_1341 : Rect 2 34 35 36 13938 16261 :=
  horiz r101_1292 r101_1293

theorem j101_1342 : Rect 2 34 35 36 16261 18584 :=
  horiz r101_1294 r101_1295

theorem j101_1343 : Rect 2 34 35 36 13938 18584 :=
  horiz j101_1341 j101_1342

theorem j101_1344 : Rect 2 34 35 36 9292 18584 :=
  horiz j101_1340 j101_1343

theorem j101_1345 : Rect 2 34 35 36 1 18584 :=
  horiz j101_1337 j101_1344

theorem j101_1346 : Rect 2 34 35 36 18584 20906 :=
  horiz r101_1296 r101_1297

theorem j101_1347 : Rect 2 34 35 36 20906 23229 :=
  horiz r101_1298 r101_1299

theorem j101_1348 : Rect 2 34 35 36 18584 23229 :=
  horiz j101_1346 j101_1347

theorem j101_1349 : Rect 2 34 35 36 23229 25552 :=
  horiz r101_1300 r101_1301

theorem j101_1350 : Rect 2 34 35 36 25552 27875 :=
  horiz r101_1302 r101_1303

theorem j101_1351 : Rect 2 34 35 36 23229 27875 :=
  horiz j101_1349 j101_1350

theorem j101_1352 : Rect 2 34 35 36 18584 27875 :=
  horiz j101_1348 j101_1351

theorem j101_1353 : Rect 2 34 35 36 27875 30198 :=
  horiz r101_1304 r101_1305

theorem j101_1354 : Rect 2 34 35 36 30198 32521 :=
  horiz r101_1306 r101_1307

theorem j101_1355 : Rect 2 34 35 36 27875 32521 :=
  horiz j101_1353 j101_1354

theorem j101_1356 : Rect 2 34 35 36 32521 34844 :=
  horiz r101_1308 r101_1309

theorem j101_1357 : Rect 2 34 35 36 34844 37167 :=
  horiz r101_1310 r101_1311

theorem j101_1358 : Rect 2 34 35 36 32521 37167 :=
  horiz j101_1356 j101_1357

theorem j101_1359 : Rect 2 34 35 36 27875 37167 :=
  horiz j101_1355 j101_1358

theorem j101_1360 : Rect 2 34 35 36 18584 37167 :=
  horiz j101_1352 j101_1359

theorem j101_1361 : Rect 2 34 35 36 1 37167 :=
  horiz j101_1345 j101_1360

theorem b101_35_36 : Done 2 34 [⟨35,36,37166,0⟩] :=
  one (R := 37166) j101_1361

theorem b101_34_36 : Done 2 34 [⟨34,35,40492,0⟩,⟨35,36,37166,0⟩] :=
  join b101_34_35 b101_35_36

theorem j101_1364 : Rect 2 34 36 37 1 2229 :=
  horiz r101_1312 r101_1313

theorem j101_1365 : Rect 2 34 36 37 2229 4457 :=
  horiz r101_1314 r101_1315

theorem j101_1366 : Rect 2 34 36 37 1 4457 :=
  horiz j101_1364 j101_1365

theorem j101_1367 : Rect 2 34 36 37 4457 6685 :=
  horiz r101_1316 r101_1317

theorem j101_1368 : Rect 2 34 36 37 6685 8913 :=
  horiz r101_1318 r101_1319

theorem j101_1369 : Rect 2 34 36 37 4457 8913 :=
  horiz j101_1367 j101_1368

theorem j101_1370 : Rect 2 34 36 37 1 8913 :=
  horiz j101_1366 j101_1369

theorem j101_1371 : Rect 2 34 36 37 8913 11141 :=
  horiz r101_1320 r101_1321

theorem j101_1372 : Rect 2 34 36 37 11141 13369 :=
  horiz r101_1322 r101_1323

theorem j101_1373 : Rect 2 34 36 37 8913 13369 :=
  horiz j101_1371 j101_1372

theorem j101_1374 : Rect 2 34 36 37 13369 15597 :=
  horiz r101_1324 r101_1325

theorem j101_1375 : Rect 2 34 36 37 15597 17825 :=
  horiz r101_1326 r101_1327

theorem j101_1376 : Rect 2 34 36 37 13369 17825 :=
  horiz j101_1374 j101_1375

theorem j101_1377 : Rect 2 34 36 37 8913 17825 :=
  horiz j101_1373 j101_1376

theorem j101_1378 : Rect 2 34 36 37 1 17825 :=
  horiz j101_1370 j101_1377

theorem j101_1379 : Rect 2 34 36 37 17825 20053 :=
  horiz r101_1328 r101_1329

theorem j101_1380 : Rect 2 34 36 37 20053 22281 :=
  horiz r101_1330 r101_1331

theorem j101_1381 : Rect 2 34 36 37 17825 22281 :=
  horiz j101_1379 j101_1380

theorem j101_1382 : Rect 2 34 36 37 22281 24509 :=
  horiz r101_1332 r101_1333

theorem j101_1383 : Rect 2 34 36 37 24509 26737 :=
  horiz r101_1334 r101_1335

theorem j101_1384 : Rect 2 34 36 37 22281 26737 :=
  horiz j101_1382 j101_1383

theorem j101_1385 : Rect 2 34 36 37 17825 26737 :=
  horiz j101_1381 j101_1384

theorem j101_1386 : Rect 2 34 36 37 26737 28965 :=
  horiz r101_1336 r101_1337

theorem j101_1387 : Rect 2 34 36 37 28965 31193 :=
  horiz r101_1338 r101_1339

theorem j101_1388 : Rect 2 34 36 37 26737 31193 :=
  horiz j101_1386 j101_1387

theorem j101_1389 : Rect 2 34 36 37 31193 33421 :=
  horiz r101_1340 r101_1341

theorem j101_1390 : Rect 2 34 36 37 33421 35650 :=
  horiz r101_1342 r101_1343

theorem j101_1391 : Rect 2 34 36 37 31193 35650 :=
  horiz j101_1389 j101_1390

theorem j101_1392 : Rect 2 34 36 37 26737 35650 :=
  horiz j101_1388 j101_1391

theorem j101_1393 : Rect 2 34 36 37 17825 35650 :=
  horiz j101_1385 j101_1392

theorem j101_1394 : Rect 2 34 36 37 1 35650 :=
  horiz j101_1378 j101_1393

theorem b101_36_37 : Done 2 34 [⟨36,37,35649,0⟩] :=
  one (R := 35649) j101_1394

theorem j101_1396 : Rect 2 34 37 38 1 2055 :=
  horiz r101_1344 r101_1345

theorem j101_1397 : Rect 2 34 37 38 2055 4110 :=
  horiz r101_1346 r101_1347

theorem j101_1398 : Rect 2 34 37 38 1 4110 :=
  horiz j101_1396 j101_1397

theorem j101_1399 : Rect 2 34 37 38 4110 6164 :=
  horiz r101_1348 r101_1349

theorem j101_1400 : Rect 2 34 37 38 6164 8219 :=
  horiz r101_1350 r101_1351

theorem j101_1401 : Rect 2 34 37 38 4110 8219 :=
  horiz j101_1399 j101_1400

theorem j101_1402 : Rect 2 34 37 38 1 8219 :=
  horiz j101_1398 j101_1401

theorem j101_1403 : Rect 2 34 37 38 8219 10273 :=
  horiz r101_1352 r101_1353

theorem j101_1404 : Rect 2 34 37 38 10273 12328 :=
  horiz r101_1354 r101_1355

theorem j101_1405 : Rect 2 34 37 38 8219 12328 :=
  horiz j101_1403 j101_1404

theorem j101_1406 : Rect 2 34 37 38 12328 14382 :=
  horiz r101_1356 r101_1357

theorem j101_1407 : Rect 2 34 37 38 14382 16437 :=
  horiz r101_1358 r101_1359

theorem j101_1408 : Rect 2 34 37 38 12328 16437 :=
  horiz j101_1406 j101_1407

theorem j101_1409 : Rect 2 34 37 38 8219 16437 :=
  horiz j101_1405 j101_1408

theorem j101_1410 : Rect 2 34 37 38 1 16437 :=
  horiz j101_1402 j101_1409

theorem j101_1411 : Rect 2 34 37 38 16437 18491 :=
  horiz r101_1360 r101_1361

theorem j101_1412 : Rect 2 34 37 38 18491 20546 :=
  horiz r101_1362 r101_1363

theorem j101_1413 : Rect 2 34 37 38 16437 20546 :=
  horiz j101_1411 j101_1412

theorem j101_1414 : Rect 2 34 37 38 20546 22600 :=
  horiz r101_1364 r101_1365

theorem j101_1415 : Rect 2 34 37 38 22600 24655 :=
  horiz r101_1366 r101_1367

theorem j101_1416 : Rect 2 34 37 38 20546 24655 :=
  horiz j101_1414 j101_1415

theorem j101_1417 : Rect 2 34 37 38 16437 24655 :=
  horiz j101_1413 j101_1416

theorem j101_1418 : Rect 2 34 37 38 24655 26709 :=
  horiz r101_1368 r101_1369

theorem j101_1419 : Rect 2 34 37 38 26709 28764 :=
  horiz r101_1370 r101_1371

theorem j101_1420 : Rect 2 34 37 38 24655 28764 :=
  horiz j101_1418 j101_1419

theorem j101_1421 : Rect 2 34 37 38 28764 30818 :=
  horiz r101_1372 r101_1373

theorem j101_1422 : Rect 2 34 37 38 30818 32873 :=
  horiz r101_1374 r101_1375

theorem j101_1423 : Rect 2 34 37 38 28764 32873 :=
  horiz j101_1421 j101_1422

theorem j101_1424 : Rect 2 34 37 38 24655 32873 :=
  horiz j101_1420 j101_1423

theorem j101_1425 : Rect 2 34 37 38 16437 32873 :=
  horiz j101_1417 j101_1424

theorem j101_1426 : Rect 2 34 37 38 1 32873 :=
  horiz j101_1410 j101_1425

theorem b101_37_38 : Done 2 34 [⟨37,38,32872,0⟩] :=
  one (R := 32872) j101_1426

theorem b101_36_38 : Done 2 34 [⟨36,37,35649,0⟩,⟨37,38,32872,0⟩] :=
  join b101_36_37 b101_37_38

theorem b101_34_38 : Done 2 34 [⟨34,35,40492,0⟩,⟨35,36,37166,0⟩,⟨36,37,35649,0⟩,⟨37,38,32872,0⟩] :=
  join b101_34_36 b101_36_38

theorem j101_1430 : Rect 2 34 38 39 1 1976 :=
  horiz r101_1376 r101_1377

theorem j101_1431 : Rect 2 34 38 39 1976 3951 :=
  horiz r101_1378 r101_1379

theorem j101_1432 : Rect 2 34 38 39 1 3951 :=
  horiz j101_1430 j101_1431

theorem j101_1433 : Rect 2 34 38 39 3951 5926 :=
  horiz r101_1380 r101_1381

theorem j101_1434 : Rect 2 34 38 39 5926 7901 :=
  horiz r101_1382 r101_1383

theorem j101_1435 : Rect 2 34 38 39 3951 7901 :=
  horiz j101_1433 j101_1434

theorem j101_1436 : Rect 2 34 38 39 1 7901 :=
  horiz j101_1432 j101_1435

theorem j101_1437 : Rect 2 34 38 39 7901 9876 :=
  horiz r101_1384 r101_1385

theorem j101_1438 : Rect 2 34 38 39 9876 11851 :=
  horiz r101_1386 r101_1387

theorem j101_1439 : Rect 2 34 38 39 7901 11851 :=
  horiz j101_1437 j101_1438

theorem j101_1440 : Rect 2 34 38 39 11851 13826 :=
  horiz r101_1388 r101_1389

theorem j101_1441 : Rect 2 34 38 39 13826 15801 :=
  horiz r101_1390 r101_1391

theorem j101_1442 : Rect 2 34 38 39 11851 15801 :=
  horiz j101_1440 j101_1441

theorem j101_1443 : Rect 2 34 38 39 7901 15801 :=
  horiz j101_1439 j101_1442

theorem j101_1444 : Rect 2 34 38 39 1 15801 :=
  horiz j101_1436 j101_1443

theorem j101_1445 : Rect 2 34 38 39 15801 17776 :=
  horiz r101_1392 r101_1393

theorem j101_1446 : Rect 2 34 38 39 17776 19751 :=
  horiz r101_1394 r101_1395

theorem j101_1447 : Rect 2 34 38 39 15801 19751 :=
  horiz j101_1445 j101_1446

theorem j101_1448 : Rect 2 34 38 39 19751 21726 :=
  horiz r101_1396 r101_1397

theorem j101_1449 : Rect 2 34 38 39 21726 23701 :=
  horiz r101_1398 r101_1399

theorem j101_1450 : Rect 2 34 38 39 19751 23701 :=
  horiz j101_1448 j101_1449

theorem j101_1451 : Rect 2 34 38 39 15801 23701 :=
  horiz j101_1447 j101_1450

theorem j101_1452 : Rect 2 34 38 39 23701 25676 :=
  horiz r101_1400 r101_1401

theorem j101_1453 : Rect 2 34 38 39 25676 27651 :=
  horiz r101_1402 r101_1403

theorem j101_1454 : Rect 2 34 38 39 23701 27651 :=
  horiz j101_1452 j101_1453

theorem j101_1455 : Rect 2 34 38 39 27651 29626 :=
  horiz r101_1404 r101_1405

theorem j101_1456 : Rect 2 34 38 39 29626 31601 :=
  horiz r101_1406 r101_1407

theorem j101_1457 : Rect 2 34 38 39 27651 31601 :=
  horiz j101_1455 j101_1456

theorem j101_1458 : Rect 2 34 38 39 23701 31601 :=
  horiz j101_1454 j101_1457

theorem j101_1459 : Rect 2 34 38 39 15801 31601 :=
  horiz j101_1451 j101_1458

theorem j101_1460 : Rect 2 34 38 39 1 31601 :=
  horiz j101_1444 j101_1459

theorem b101_38_39 : Done 2 34 [⟨38,39,31600,0⟩] :=
  one (R := 31600) j101_1460

theorem j101_1462 : Rect 2 34 39 40 1 1829 :=
  horiz r101_1408 r101_1409

theorem j101_1463 : Rect 2 34 39 40 1829 3658 :=
  horiz r101_1410 r101_1411

theorem j101_1464 : Rect 2 34 39 40 1 3658 :=
  horiz j101_1462 j101_1463

theorem j101_1465 : Rect 2 34 39 40 3658 5487 :=
  horiz r101_1412 r101_1413

theorem j101_1466 : Rect 2 34 39 40 5487 7316 :=
  horiz r101_1414 r101_1415

theorem j101_1467 : Rect 2 34 39 40 3658 7316 :=
  horiz j101_1465 j101_1466

theorem j101_1468 : Rect 2 34 39 40 1 7316 :=
  horiz j101_1464 j101_1467

theorem j101_1469 : Rect 2 34 39 40 7316 9144 :=
  horiz r101_1416 r101_1417

theorem j101_1470 : Rect 2 34 39 40 9144 10973 :=
  horiz r101_1418 r101_1419

theorem j101_1471 : Rect 2 34 39 40 7316 10973 :=
  horiz j101_1469 j101_1470

theorem j101_1472 : Rect 2 34 39 40 10973 12802 :=
  horiz r101_1420 r101_1421

theorem j101_1473 : Rect 2 34 39 40 12802 14631 :=
  horiz r101_1422 r101_1423

theorem j101_1474 : Rect 2 34 39 40 10973 14631 :=
  horiz j101_1472 j101_1473

theorem j101_1475 : Rect 2 34 39 40 7316 14631 :=
  horiz j101_1471 j101_1474

theorem j101_1476 : Rect 2 34 39 40 1 14631 :=
  horiz j101_1468 j101_1475

theorem j101_1477 : Rect 2 34 39 40 14631 16459 :=
  horiz r101_1424 r101_1425

theorem j101_1478 : Rect 2 34 39 40 16459 18288 :=
  horiz r101_1426 r101_1427

theorem j101_1479 : Rect 2 34 39 40 14631 18288 :=
  horiz j101_1477 j101_1478

theorem j101_1480 : Rect 2 34 39 40 18288 20117 :=
  horiz r101_1428 r101_1429

theorem j101_1481 : Rect 2 34 39 40 20117 21946 :=
  horiz r101_1430 r101_1431

theorem j101_1482 : Rect 2 34 39 40 18288 21946 :=
  horiz j101_1480 j101_1481

theorem j101_1483 : Rect 2 34 39 40 14631 21946 :=
  horiz j101_1479 j101_1482

theorem j101_1484 : Rect 2 34 39 40 21946 23774 :=
  horiz r101_1432 r101_1433

theorem j101_1485 : Rect 2 34 39 40 23774 25603 :=
  horiz r101_1434 r101_1435

theorem j101_1486 : Rect 2 34 39 40 21946 25603 :=
  horiz j101_1484 j101_1485

theorem j101_1487 : Rect 2 34 39 40 25603 27432 :=
  horiz r101_1436 r101_1437

theorem j101_1488 : Rect 2 34 39 40 27432 29261 :=
  horiz r101_1438 r101_1439

theorem j101_1489 : Rect 2 34 39 40 25603 29261 :=
  horiz j101_1487 j101_1488

theorem j101_1490 : Rect 2 34 39 40 21946 29261 :=
  horiz j101_1486 j101_1489

theorem j101_1491 : Rect 2 34 39 40 14631 29261 :=
  horiz j101_1483 j101_1490

theorem j101_1492 : Rect 2 34 39 40 1 29261 :=
  horiz j101_1476 j101_1491

theorem b101_39_40 : Done 2 34 [⟨39,40,29260,0⟩] :=
  one (R := 29260) j101_1492

theorem b101_38_40 : Done 2 34 [⟨38,39,31600,0⟩,⟨39,40,29260,0⟩] :=
  join b101_38_39 b101_39_40

theorem j101_1495 : Rect 2 34 40 41 1 1762 :=
  horiz r101_1440 r101_1441

theorem j101_1496 : Rect 2 34 40 41 1762 3523 :=
  horiz r101_1442 r101_1443

theorem j101_1497 : Rect 2 34 40 41 1 3523 :=
  horiz j101_1495 j101_1496

theorem j101_1498 : Rect 2 34 40 41 3523 5284 :=
  horiz r101_1444 r101_1445

theorem j101_1499 : Rect 2 34 40 41 5284 7046 :=
  horiz r101_1446 r101_1447

theorem j101_1500 : Rect 2 34 40 41 3523 7046 :=
  horiz j101_1498 j101_1499

theorem j101_1501 : Rect 2 34 40 41 1 7046 :=
  horiz j101_1497 j101_1500

theorem j101_1502 : Rect 2 34 40 41 7046 8807 :=
  horiz r101_1448 r101_1449

theorem j101_1503 : Rect 2 34 40 41 8807 10569 :=
  horiz r101_1450 r101_1451

theorem j101_1504 : Rect 2 34 40 41 7046 10569 :=
  horiz j101_1502 j101_1503

theorem j101_1505 : Rect 2 34 40 41 10569 12330 :=
  horiz r101_1452 r101_1453

theorem j101_1506 : Rect 2 34 40 41 12330 14092 :=
  horiz r101_1454 r101_1455

theorem j101_1507 : Rect 2 34 40 41 10569 14092 :=
  horiz j101_1505 j101_1506

theorem j101_1508 : Rect 2 34 40 41 7046 14092 :=
  horiz j101_1504 j101_1507

theorem j101_1509 : Rect 2 34 40 41 1 14092 :=
  horiz j101_1501 j101_1508

theorem j101_1510 : Rect 2 34 40 41 14092 15853 :=
  horiz r101_1456 r101_1457

theorem j101_1511 : Rect 2 34 40 41 15853 17615 :=
  horiz r101_1458 r101_1459

theorem j101_1512 : Rect 2 34 40 41 14092 17615 :=
  horiz j101_1510 j101_1511

theorem j101_1513 : Rect 2 34 40 41 17615 19376 :=
  horiz r101_1460 r101_1461

theorem j101_1514 : Rect 2 34 40 41 19376 21138 :=
  horiz r101_1462 r101_1463

theorem j101_1515 : Rect 2 34 40 41 17615 21138 :=
  horiz j101_1513 j101_1514

theorem j101_1516 : Rect 2 34 40 41 14092 21138 :=
  horiz j101_1512 j101_1515

theorem j101_1517 : Rect 2 34 40 41 21138 22899 :=
  horiz r101_1464 r101_1465

theorem j101_1518 : Rect 2 34 40 41 22899 24661 :=
  horiz r101_1466 r101_1467

theorem j101_1519 : Rect 2 34 40 41 21138 24661 :=
  horiz j101_1517 j101_1518

theorem j101_1520 : Rect 2 34 40 41 24661 26422 :=
  horiz r101_1468 r101_1469

theorem j101_1521 : Rect 2 34 40 41 26422 28184 :=
  horiz r101_1470 r101_1471

theorem j101_1522 : Rect 2 34 40 41 24661 28184 :=
  horiz j101_1520 j101_1521

theorem j101_1523 : Rect 2 34 40 41 21138 28184 :=
  horiz j101_1519 j101_1522

theorem j101_1524 : Rect 2 34 40 41 14092 28184 :=
  horiz j101_1516 j101_1523

theorem j101_1525 : Rect 2 34 40 41 1 28184 :=
  horiz j101_1509 j101_1524

theorem b101_40_41 : Done 2 34 [⟨40,41,28183,0⟩] :=
  one (R := 28183) j101_1525

theorem j101_1527 : Rect 2 34 41 42 1 1638 :=
  horiz r101_1472 r101_1473

theorem j101_1528 : Rect 2 34 41 42 1638 3275 :=
  horiz r101_1474 r101_1475

theorem j101_1529 : Rect 2 34 41 42 1 3275 :=
  horiz j101_1527 j101_1528

theorem j101_1530 : Rect 2 34 41 42 3275 4912 :=
  horiz r101_1476 r101_1477

theorem j101_1531 : Rect 2 34 41 42 4912 6549 :=
  horiz r101_1478 r101_1479

theorem j101_1532 : Rect 2 34 41 42 3275 6549 :=
  horiz j101_1530 j101_1531

theorem j101_1533 : Rect 2 34 41 42 1 6549 :=
  horiz j101_1529 j101_1532

theorem j101_1534 : Rect 2 34 41 42 6549 8186 :=
  horiz r101_1480 r101_1481

theorem j101_1535 : Rect 2 34 41 42 8186 9823 :=
  horiz r101_1482 r101_1483

theorem j101_1536 : Rect 2 34 41 42 6549 9823 :=
  horiz j101_1534 j101_1535

theorem j101_1537 : Rect 2 34 41 42 9823 11460 :=
  horiz r101_1484 r101_1485

theorem j101_1538 : Rect 2 34 41 42 11460 13098 :=
  horiz r101_1486 r101_1487

theorem j101_1539 : Rect 2 34 41 42 9823 13098 :=
  horiz j101_1537 j101_1538

theorem j101_1540 : Rect 2 34 41 42 6549 13098 :=
  horiz j101_1536 j101_1539

theorem j101_1541 : Rect 2 34 41 42 1 13098 :=
  horiz j101_1533 j101_1540

theorem j101_1542 : Rect 2 34 41 42 13098 14735 :=
  horiz r101_1488 r101_1489

theorem j101_1543 : Rect 2 34 41 42 14735 16372 :=
  horiz r101_1490 r101_1491

theorem j101_1544 : Rect 2 34 41 42 13098 16372 :=
  horiz j101_1542 j101_1543

theorem j101_1545 : Rect 2 34 41 42 16372 18009 :=
  horiz r101_1492 r101_1493

theorem j101_1546 : Rect 2 34 41 42 18009 19646 :=
  horiz r101_1494 r101_1495

theorem j101_1547 : Rect 2 34 41 42 16372 19646 :=
  horiz j101_1545 j101_1546

theorem j101_1548 : Rect 2 34 41 42 13098 19646 :=
  horiz j101_1544 j101_1547

theorem j101_1549 : Rect 2 34 41 42 19646 21283 :=
  horiz r101_1496 r101_1497

theorem j101_1550 : Rect 2 34 41 42 21283 22920 :=
  horiz r101_1498 r101_1499

theorem j101_1551 : Rect 2 34 41 42 19646 22920 :=
  horiz j101_1549 j101_1550

theorem j101_1552 : Rect 2 34 41 42 22920 24557 :=
  horiz r101_1500 r101_1501

theorem j101_1553 : Rect 2 34 41 42 24557 26195 :=
  horiz r101_1502 r101_1503

theorem j101_1554 : Rect 2 34 41 42 22920 26195 :=
  horiz j101_1552 j101_1553

theorem j101_1555 : Rect 2 34 41 42 19646 26195 :=
  horiz j101_1551 j101_1554

theorem j101_1556 : Rect 2 34 41 42 13098 26195 :=
  horiz j101_1548 j101_1555

theorem j101_1557 : Rect 2 34 41 42 1 26195 :=
  horiz j101_1541 j101_1556

theorem b101_41_42 : Done 2 34 [⟨41,42,26194,0⟩] :=
  one (R := 26194) j101_1557

theorem b101_40_42 : Done 2 34 [⟨40,41,28183,0⟩,⟨41,42,26194,0⟩] :=
  join b101_40_41 b101_41_42

theorem b101_38_42 : Done 2 34 [⟨38,39,31600,0⟩,⟨39,40,29260,0⟩,⟨40,41,28183,0⟩,⟨41,42,26194,0⟩] :=
  join b101_38_40 b101_40_42

theorem b101_34_42 : Done 2 34 [⟨34,35,40492,0⟩,⟨35,36,37166,0⟩,⟨36,37,35649,0⟩,⟨37,38,32872,0⟩,⟨38,39,31600,0⟩,⟨39,40,29260,0⟩,⟨40,41,28183,0⟩,⟨41,42,26194,0⟩] :=
  join b101_34_38 b101_38_42

theorem j101_1562 : Rect 2 34 42 43 1 1580 :=
  horiz r101_1504 r101_1505

theorem j101_1563 : Rect 2 34 42 43 1580 3160 :=
  horiz r101_1506 r101_1507

theorem j101_1564 : Rect 2 34 42 43 1 3160 :=
  horiz j101_1562 j101_1563

theorem j101_1565 : Rect 2 34 42 43 3160 4739 :=
  horiz r101_1508 r101_1509

theorem j101_1566 : Rect 2 34 42 43 4739 6319 :=
  horiz r101_1510 r101_1511

theorem j101_1567 : Rect 2 34 42 43 3160 6319 :=
  horiz j101_1565 j101_1566

theorem j101_1568 : Rect 2 34 42 43 1 6319 :=
  horiz j101_1564 j101_1567

theorem j101_1569 : Rect 2 34 42 43 6319 7898 :=
  horiz r101_1512 r101_1513

theorem j101_1570 : Rect 2 34 42 43 7898 9478 :=
  horiz r101_1514 r101_1515

theorem j101_1571 : Rect 2 34 42 43 6319 9478 :=
  horiz j101_1569 j101_1570

theorem j101_1572 : Rect 2 34 42 43 9478 11058 :=
  horiz r101_1516 r101_1517

theorem j101_1573 : Rect 2 34 42 43 11058 12638 :=
  horiz r101_1518 r101_1519

theorem j101_1574 : Rect 2 34 42 43 9478 12638 :=
  horiz j101_1572 j101_1573

theorem j101_1575 : Rect 2 34 42 43 6319 12638 :=
  horiz j101_1571 j101_1574

theorem j101_1576 : Rect 2 34 42 43 1 12638 :=
  horiz j101_1568 j101_1575

theorem j101_1577 : Rect 2 34 42 43 12638 14217 :=
  horiz r101_1520 r101_1521

theorem j101_1578 : Rect 2 34 42 43 14217 15797 :=
  horiz r101_1522 r101_1523

theorem j101_1579 : Rect 2 34 42 43 12638 15797 :=
  horiz j101_1577 j101_1578

theorem j101_1580 : Rect 2 34 42 43 15797 17377 :=
  horiz r101_1524 r101_1525

theorem j101_1581 : Rect 2 34 42 43 17377 18957 :=
  horiz r101_1526 r101_1527

theorem j101_1582 : Rect 2 34 42 43 15797 18957 :=
  horiz j101_1580 j101_1581

theorem j101_1583 : Rect 2 34 42 43 12638 18957 :=
  horiz j101_1579 j101_1582

theorem j101_1584 : Rect 2 34 42 43 18957 20536 :=
  horiz r101_1528 r101_1529

theorem j101_1585 : Rect 2 34 42 43 20536 22116 :=
  horiz r101_1530 r101_1531

theorem j101_1586 : Rect 2 34 42 43 18957 22116 :=
  horiz j101_1584 j101_1585

theorem j101_1587 : Rect 2 34 42 43 22116 23696 :=
  horiz r101_1532 r101_1533

theorem j101_1588 : Rect 2 34 42 43 23696 25276 :=
  horiz r101_1534 r101_1535

theorem j101_1589 : Rect 2 34 42 43 22116 25276 :=
  horiz j101_1587 j101_1588

theorem j101_1590 : Rect 2 34 42 43 18957 25276 :=
  horiz j101_1586 j101_1589

theorem j101_1591 : Rect 2 34 42 43 12638 25276 :=
  horiz j101_1583 j101_1590

theorem j101_1592 : Rect 2 34 42 43 1 25276 :=
  horiz j101_1576 j101_1591

theorem b101_42_43 : Done 2 34 [⟨42,43,25275,0⟩] :=
  one (R := 25275) j101_1592

theorem j101_1594 : Rect 2 34 43 44 1 2947 :=
  horiz r101_1536 r101_1537

theorem j101_1595 : Rect 2 34 43 44 2947 5894 :=
  horiz r101_1538 r101_1539

theorem j101_1596 : Rect 2 34 43 44 1 5894 :=
  horiz j101_1594 j101_1595

theorem j101_1597 : Rect 2 34 43 44 5894 8840 :=
  horiz r101_1540 r101_1541

theorem j101_1598 : Rect 2 34 43 44 8840 11787 :=
  horiz r101_1542 r101_1543

theorem j101_1599 : Rect 2 34 43 44 5894 11787 :=
  horiz j101_1597 j101_1598

theorem j101_1600 : Rect 2 34 43 44 1 11787 :=
  horiz j101_1596 j101_1599

theorem j101_1601 : Rect 2 34 43 44 11787 14733 :=
  horiz r101_1544 r101_1545

theorem j101_1602 : Rect 2 34 43 44 14733 17680 :=
  horiz r101_1546 r101_1547

theorem j101_1603 : Rect 2 34 43 44 11787 17680 :=
  horiz j101_1601 j101_1602

theorem j101_1604 : Rect 2 34 43 44 17680 20626 :=
  horiz r101_1548 r101_1549

theorem j101_1605 : Rect 2 34 43 44 20626 23573 :=
  horiz r101_1550 r101_1551

theorem j101_1606 : Rect 2 34 43 44 17680 23573 :=
  horiz j101_1604 j101_1605

theorem j101_1607 : Rect 2 34 43 44 11787 23573 :=
  horiz j101_1603 j101_1606

theorem j101_1608 : Rect 2 34 43 44 1 23573 :=
  horiz j101_1600 j101_1607

theorem b101_43_44 : Done 2 34 [⟨43,44,23572,0⟩] :=
  one (R := 23572) j101_1608

theorem b101_42_44 : Done 2 34 [⟨42,43,25275,0⟩,⟨43,44,23572,0⟩] :=
  join b101_42_43 b101_43_44

theorem j101_1611 : Rect 2 34 44 45 1 2848 :=
  horiz r101_1552 r101_1553

theorem j101_1612 : Rect 2 34 44 45 2848 5696 :=
  horiz r101_1554 r101_1555

theorem j101_1613 : Rect 2 34 44 45 1 5696 :=
  horiz j101_1611 j101_1612

theorem j101_1614 : Rect 2 34 44 45 5696 8544 :=
  horiz r101_1556 r101_1557

theorem j101_1615 : Rect 2 34 44 45 8544 11392 :=
  horiz r101_1558 r101_1559

theorem j101_1616 : Rect 2 34 44 45 5696 11392 :=
  horiz j101_1614 j101_1615

theorem j101_1617 : Rect 2 34 44 45 1 11392 :=
  horiz j101_1613 j101_1616

theorem j101_1618 : Rect 2 34 44 45 11392 14239 :=
  horiz r101_1560 r101_1561

theorem j101_1619 : Rect 2 34 44 45 14239 17087 :=
  horiz r101_1562 r101_1563

theorem j101_1620 : Rect 2 34 44 45 11392 17087 :=
  horiz j101_1618 j101_1619

theorem j101_1621 : Rect 2 34 44 45 17087 19935 :=
  horiz r101_1564 r101_1565

theorem j101_1622 : Rect 2 34 44 45 19935 22783 :=
  horiz r101_1566 r101_1567

theorem j101_1623 : Rect 2 34 44 45 17087 22783 :=
  horiz j101_1621 j101_1622

theorem j101_1624 : Rect 2 34 44 45 11392 22783 :=
  horiz j101_1620 j101_1623

theorem j101_1625 : Rect 2 34 44 45 1 22783 :=
  horiz j101_1617 j101_1624

theorem b101_44_45 : Done 2 34 [⟨44,45,22782,0⟩] :=
  one (R := 22782) j101_1625

theorem j101_1627 : Rect 2 34 45 46 1 2665 :=
  horiz r101_1568 r101_1569

theorem j101_1628 : Rect 2 34 45 46 2665 5329 :=
  horiz r101_1570 r101_1571

theorem j101_1629 : Rect 2 34 45 46 1 5329 :=
  horiz j101_1627 j101_1628

theorem j101_1630 : Rect 2 34 45 46 5329 7993 :=
  horiz r101_1572 r101_1573

theorem j101_1631 : Rect 2 34 45 46 7993 10657 :=
  horiz r101_1574 r101_1575

theorem j101_1632 : Rect 2 34 45 46 5329 10657 :=
  horiz j101_1630 j101_1631

theorem j101_1633 : Rect 2 34 45 46 1 10657 :=
  horiz j101_1629 j101_1632

theorem j101_1634 : Rect 2 34 45 46 10657 13321 :=
  horiz r101_1576 r101_1577

theorem j101_1635 : Rect 2 34 45 46 13321 15985 :=
  horiz r101_1578 r101_1579

theorem j101_1636 : Rect 2 34 45 46 10657 15985 :=
  horiz j101_1634 j101_1635

theorem j101_1637 : Rect 2 34 45 46 15985 18649 :=
  horiz r101_1580 r101_1581

theorem j101_1638 : Rect 2 34 45 46 18649 21313 :=
  horiz r101_1582 r101_1583

theorem j101_1639 : Rect 2 34 45 46 15985 21313 :=
  horiz j101_1637 j101_1638

theorem j101_1640 : Rect 2 34 45 46 10657 21313 :=
  horiz j101_1636 j101_1639

theorem j101_1641 : Rect 2 34 45 46 1 21313 :=
  horiz j101_1633 j101_1640

theorem b101_45_46 : Done 2 34 [⟨45,46,21312,0⟩] :=
  one (R := 21312) j101_1641

theorem b101_44_46 : Done 2 34 [⟨44,45,22782,0⟩,⟨45,46,21312,0⟩] :=
  join b101_44_45 b101_45_46

theorem b101_42_46 : Done 2 34 [⟨42,43,25275,0⟩,⟨43,44,23572,0⟩,⟨44,45,22782,0⟩,⟨45,46,21312,0⟩] :=
  join b101_42_44 b101_44_46

theorem j101_1645 : Rect 2 34 46 47 1 2579 :=
  horiz r101_1584 r101_1585

theorem j101_1646 : Rect 2 34 46 47 2579 5158 :=
  horiz r101_1586 r101_1587

theorem j101_1647 : Rect 2 34 46 47 1 5158 :=
  horiz j101_1645 j101_1646

theorem j101_1648 : Rect 2 34 46 47 5158 7736 :=
  horiz r101_1588 r101_1589

theorem j101_1649 : Rect 2 34 46 47 7736 10315 :=
  horiz r101_1590 r101_1591

theorem j101_1650 : Rect 2 34 46 47 5158 10315 :=
  horiz j101_1648 j101_1649

theorem j101_1651 : Rect 2 34 46 47 1 10315 :=
  horiz j101_1647 j101_1650

theorem j101_1652 : Rect 2 34 46 47 10315 12893 :=
  horiz r101_1592 r101_1593

theorem j101_1653 : Rect 2 34 46 47 12893 15472 :=
  horiz r101_1594 r101_1595

theorem j101_1654 : Rect 2 34 46 47 10315 15472 :=
  horiz j101_1652 j101_1653

theorem j101_1655 : Rect 2 34 46 47 15472 18050 :=
  horiz r101_1596 r101_1597

theorem j101_1656 : Rect 2 34 46 47 18050 20629 :=
  horiz r101_1598 r101_1599

theorem j101_1657 : Rect 2 34 46 47 15472 20629 :=
  horiz j101_1655 j101_1656

theorem j101_1658 : Rect 2 34 46 47 10315 20629 :=
  horiz j101_1654 j101_1657

theorem j101_1659 : Rect 2 34 46 47 1 20629 :=
  horiz j101_1651 j101_1658

theorem b101_46_47 : Done 2 34 [⟨46,47,20628,0⟩] :=
  one (R := 20628) j101_1659

theorem j101_1661 : Rect 2 34 47 48 1 2420 :=
  horiz r101_1600 r101_1601

theorem j101_1662 : Rect 2 34 47 48 2420 4839 :=
  horiz r101_1602 r101_1603

theorem j101_1663 : Rect 2 34 47 48 1 4839 :=
  horiz j101_1661 j101_1662

theorem j101_1664 : Rect 2 34 47 48 4839 7258 :=
  horiz r101_1604 r101_1605

theorem j101_1665 : Rect 2 34 47 48 7258 9677 :=
  horiz r101_1606 r101_1607

theorem j101_1666 : Rect 2 34 47 48 4839 9677 :=
  horiz j101_1664 j101_1665

theorem j101_1667 : Rect 2 34 47 48 1 9677 :=
  horiz j101_1663 j101_1666

theorem j101_1668 : Rect 2 34 47 48 9677 12096 :=
  horiz r101_1608 r101_1609

theorem j101_1669 : Rect 2 34 47 48 12096 14515 :=
  horiz r101_1610 r101_1611

theorem j101_1670 : Rect 2 34 47 48 9677 14515 :=
  horiz j101_1668 j101_1669

theorem j101_1671 : Rect 2 34 47 48 14515 16934 :=
  horiz r101_1612 r101_1613

theorem j101_1672 : Rect 2 34 47 48 16934 19354 :=
  horiz r101_1614 r101_1615

theorem j101_1673 : Rect 2 34 47 48 14515 19354 :=
  horiz j101_1671 j101_1672

theorem j101_1674 : Rect 2 34 47 48 9677 19354 :=
  horiz j101_1670 j101_1673

theorem j101_1675 : Rect 2 34 47 48 1 19354 :=
  horiz j101_1667 j101_1674

theorem b101_47_48 : Done 2 34 [⟨47,48,19353,0⟩] :=
  one (R := 19353) j101_1675

theorem b101_46_48 : Done 2 34 [⟨46,47,20628,0⟩,⟨47,48,19353,0⟩] :=
  join b101_46_47 b101_47_48

theorem j101_1678 : Rect 2 34 48 49 1 2345 :=
  horiz r101_1616 r101_1617

theorem j101_1679 : Rect 2 34 48 49 2345 4690 :=
  horiz r101_1618 r101_1619

theorem j101_1680 : Rect 2 34 48 49 1 4690 :=
  horiz j101_1678 j101_1679

theorem j101_1681 : Rect 2 34 48 49 4690 7034 :=
  horiz r101_1620 r101_1621

theorem j101_1682 : Rect 2 34 48 49 7034 9379 :=
  horiz r101_1622 r101_1623

theorem j101_1683 : Rect 2 34 48 49 4690 9379 :=
  horiz j101_1681 j101_1682

theorem j101_1684 : Rect 2 34 48 49 1 9379 :=
  horiz j101_1680 j101_1683

theorem j101_1685 : Rect 2 34 48 49 9379 11723 :=
  horiz r101_1624 r101_1625

theorem j101_1686 : Rect 2 34 48 49 11723 14068 :=
  horiz r101_1626 r101_1627

theorem j101_1687 : Rect 2 34 48 49 9379 14068 :=
  horiz j101_1685 j101_1686

theorem j101_1688 : Rect 2 34 48 49 14068 16413 :=
  horiz r101_1628 r101_1629

theorem j101_1689 : Rect 2 34 48 49 16413 18758 :=
  horiz r101_1630 r101_1631

theorem j101_1690 : Rect 2 34 48 49 14068 18758 :=
  horiz j101_1688 j101_1689

theorem j101_1691 : Rect 2 34 48 49 9379 18758 :=
  horiz j101_1687 j101_1690

theorem j101_1692 : Rect 2 34 48 49 1 18758 :=
  horiz j101_1684 j101_1691

theorem b101_48_49 : Done 2 34 [⟨48,49,18757,0⟩] :=
  one (R := 18757) j101_1692

theorem j101_1694 : Rect 2 34 49 50 1 2206 :=
  horiz r101_1632 r101_1633

theorem j101_1695 : Rect 2 34 49 50 2206 4411 :=
  horiz r101_1634 r101_1635

theorem j101_1696 : Rect 2 34 49 50 1 4411 :=
  horiz j101_1694 j101_1695

theorem j101_1697 : Rect 2 34 49 50 4411 6616 :=
  horiz r101_1636 r101_1637

theorem j101_1698 : Rect 2 34 49 50 6616 8822 :=
  horiz r101_1638 r101_1639

theorem j101_1699 : Rect 2 34 49 50 4411 8822 :=
  horiz j101_1697 j101_1698

theorem j101_1700 : Rect 2 34 49 50 1 8822 :=
  horiz j101_1696 j101_1699

theorem j101_1701 : Rect 2 34 49 50 8822 11027 :=
  horiz r101_1640 r101_1641

theorem j101_1702 : Rect 2 34 49 50 11027 13233 :=
  horiz r101_1642 r101_1643

theorem j101_1703 : Rect 2 34 49 50 8822 13233 :=
  horiz j101_1701 j101_1702

theorem j101_1704 : Rect 2 34 49 50 13233 15438 :=
  horiz r101_1644 r101_1645

theorem j101_1705 : Rect 2 34 49 50 15438 17644 :=
  horiz r101_1646 r101_1647

theorem j101_1706 : Rect 2 34 49 50 13233 17644 :=
  horiz j101_1704 j101_1705

theorem j101_1707 : Rect 2 34 49 50 8822 17644 :=
  horiz j101_1703 j101_1706

theorem j101_1708 : Rect 2 34 49 50 1 17644 :=
  horiz j101_1700 j101_1707

theorem b101_49_50 : Done 2 34 [⟨49,50,17643,0⟩] :=
  one (R := 17643) j101_1708

theorem j101_1710 : Rect 2 34 50 51 1 2141 :=
  horiz r101_1648 r101_1649

theorem j101_1711 : Rect 2 34 50 51 2141 4281 :=
  horiz r101_1650 r101_1651

theorem j101_1712 : Rect 2 34 50 51 1 4281 :=
  horiz j101_1710 j101_1711

theorem j101_1713 : Rect 2 34 50 51 4281 6421 :=
  horiz r101_1652 r101_1653

theorem j101_1714 : Rect 2 34 50 51 6421 8562 :=
  horiz r101_1654 r101_1655

theorem j101_1715 : Rect 2 34 50 51 4281 8562 :=
  horiz j101_1713 j101_1714

theorem j101_1716 : Rect 2 34 50 51 1 8562 :=
  horiz j101_1712 j101_1715

theorem j101_1717 : Rect 2 34 50 51 8562 10702 :=
  horiz r101_1656 r101_1657

theorem j101_1718 : Rect 2 34 50 51 10702 12842 :=
  horiz r101_1658 r101_1659

theorem j101_1719 : Rect 2 34 50 51 8562 12842 :=
  horiz j101_1717 j101_1718

theorem j101_1720 : Rect 2 34 50 51 12842 14982 :=
  horiz r101_1660 r101_1661

theorem j101_1721 : Rect 2 34 50 51 14982 17123 :=
  horiz r101_1662 r101_1663

theorem j101_1722 : Rect 2 34 50 51 12842 17123 :=
  horiz j101_1720 j101_1721

theorem j101_1723 : Rect 2 34 50 51 8562 17123 :=
  horiz j101_1719 j101_1722

theorem j101_1724 : Rect 2 34 50 51 1 17123 :=
  horiz j101_1716 j101_1723

theorem b101_50_51 : Done 2 34 [⟨50,51,17122,0⟩] :=
  one (R := 17122) j101_1724

theorem b101_49_51 : Done 2 34 [⟨49,50,17643,0⟩,⟨50,51,17122,0⟩] :=
  join b101_49_50 b101_50_51

theorem b101_48_51 : Done 2 34 [⟨48,49,18757,0⟩,⟨49,50,17643,0⟩,⟨50,51,17122,0⟩] :=
  join b101_48_49 b101_49_51

theorem b101_46_51 : Done 2 34 [⟨46,47,20628,0⟩,⟨47,48,19353,0⟩,⟨48,49,18757,0⟩,⟨49,50,17643,0⟩,⟨50,51,17122,0⟩] :=
  join b101_46_48 b101_48_51

theorem b101_42_51 : Done 2 34 [⟨42,43,25275,0⟩,⟨43,44,23572,0⟩,⟨44,45,22782,0⟩,⟨45,46,21312,0⟩,⟨46,47,20628,0⟩,⟨47,48,19353,0⟩,⟨48,49,18757,0⟩,⟨49,50,17643,0⟩,⟨50,51,17122,0⟩] :=
  join b101_42_46 b101_46_51

theorem b101_34_51 : Done 2 34 [⟨34,35,40492,0⟩,⟨35,36,37166,0⟩,⟨36,37,35649,0⟩,⟨37,38,32872,0⟩,⟨38,39,31600,0⟩,⟨39,40,29260,0⟩,⟨40,41,28183,0⟩,⟨41,42,26194,0⟩,⟨42,43,25275,0⟩,⟨43,44,23572,0⟩,⟨44,45,22782,0⟩,⟨45,46,21312,0⟩,⟨46,47,20628,0⟩,⟨47,48,19353,0⟩,⟨48,49,18757,0⟩,⟨49,50,17643,0⟩,⟨50,51,17122,0⟩] :=
  join b101_34_42 b101_42_51

theorem j101_1731 : Rect 2 34 51 52 1 2019 :=
  horiz r101_1664 r101_1665

theorem j101_1732 : Rect 2 34 51 52 2019 4037 :=
  horiz r101_1666 r101_1667

theorem j101_1733 : Rect 2 34 51 52 1 4037 :=
  horiz j101_1731 j101_1732

theorem j101_1734 : Rect 2 34 51 52 4037 6055 :=
  horiz r101_1668 r101_1669

theorem j101_1735 : Rect 2 34 51 52 6055 8073 :=
  horiz r101_1670 r101_1671

theorem j101_1736 : Rect 2 34 51 52 4037 8073 :=
  horiz j101_1734 j101_1735

theorem j101_1737 : Rect 2 34 51 52 1 8073 :=
  horiz j101_1733 j101_1736

theorem j101_1738 : Rect 2 34 51 52 8073 10091 :=
  horiz r101_1672 r101_1673

theorem j101_1739 : Rect 2 34 51 52 10091 12109 :=
  horiz r101_1674 r101_1675

theorem j101_1740 : Rect 2 34 51 52 8073 12109 :=
  horiz j101_1738 j101_1739

theorem j101_1741 : Rect 2 34 51 52 12109 14127 :=
  horiz r101_1676 r101_1677

theorem j101_1742 : Rect 2 34 51 52 14127 16145 :=
  horiz r101_1678 r101_1679

theorem j101_1743 : Rect 2 34 51 52 12109 16145 :=
  horiz j101_1741 j101_1742

theorem j101_1744 : Rect 2 34 51 52 8073 16145 :=
  horiz j101_1740 j101_1743

theorem j101_1745 : Rect 2 34 51 52 1 16145 :=
  horiz j101_1737 j101_1744

theorem b101_51_52 : Done 2 34 [⟨51,52,16144,0⟩] :=
  one (R := 16144) j101_1745

theorem j101_1747 : Rect 2 34 52 53 1 1961 :=
  horiz r101_1680 r101_1681

theorem j101_1748 : Rect 2 34 52 53 1961 3922 :=
  horiz r101_1682 r101_1683

theorem j101_1749 : Rect 2 34 52 53 1 3922 :=
  horiz j101_1747 j101_1748

theorem j101_1750 : Rect 2 34 52 53 3922 5882 :=
  horiz r101_1684 r101_1685

theorem j101_1751 : Rect 2 34 52 53 5882 7843 :=
  horiz r101_1686 r101_1687

theorem j101_1752 : Rect 2 34 52 53 3922 7843 :=
  horiz j101_1750 j101_1751

theorem j101_1753 : Rect 2 34 52 53 1 7843 :=
  horiz j101_1749 j101_1752

theorem j101_1754 : Rect 2 34 52 53 7843 9803 :=
  horiz r101_1688 r101_1689

theorem j101_1755 : Rect 2 34 52 53 9803 11764 :=
  horiz r101_1690 r101_1691

theorem j101_1756 : Rect 2 34 52 53 7843 11764 :=
  horiz j101_1754 j101_1755

theorem j101_1757 : Rect 2 34 52 53 11764 13725 :=
  horiz r101_1692 r101_1693

theorem j101_1758 : Rect 2 34 52 53 13725 15686 :=
  horiz r101_1694 r101_1695

theorem j101_1759 : Rect 2 34 52 53 11764 15686 :=
  horiz j101_1757 j101_1758

theorem j101_1760 : Rect 2 34 52 53 7843 15686 :=
  horiz j101_1756 j101_1759

theorem j101_1761 : Rect 2 34 52 53 1 15686 :=
  horiz j101_1753 j101_1760

theorem b101_52_53 : Done 2 34 [⟨52,53,15685,0⟩] :=
  one (R := 15685) j101_1761

theorem b101_51_53 : Done 2 34 [⟨51,52,16144,0⟩,⟨52,53,15685,0⟩] :=
  join b101_51_52 b101_52_53

theorem j101_1764 : Rect 2 34 53 54 1 1853 :=
  horiz r101_1696 r101_1697

theorem j101_1765 : Rect 2 34 53 54 1853 3706 :=
  horiz r101_1698 r101_1699

theorem j101_1766 : Rect 2 34 53 54 1 3706 :=
  horiz j101_1764 j101_1765

theorem j101_1767 : Rect 2 34 53 54 3706 5558 :=
  horiz r101_1700 r101_1701

theorem j101_1768 : Rect 2 34 53 54 5558 7411 :=
  horiz r101_1702 r101_1703

theorem j101_1769 : Rect 2 34 53 54 3706 7411 :=
  horiz j101_1767 j101_1768

theorem j101_1770 : Rect 2 34 53 54 1 7411 :=
  horiz j101_1766 j101_1769

theorem j101_1771 : Rect 2 34 53 54 7411 9263 :=
  horiz r101_1704 r101_1705

theorem j101_1772 : Rect 2 34 53 54 9263 11116 :=
  horiz r101_1706 r101_1707

theorem j101_1773 : Rect 2 34 53 54 7411 11116 :=
  horiz j101_1771 j101_1772

theorem j101_1774 : Rect 2 34 53 54 11116 12969 :=
  horiz r101_1708 r101_1709

theorem j101_1775 : Rect 2 34 53 54 12969 14822 :=
  horiz r101_1710 r101_1711

theorem j101_1776 : Rect 2 34 53 54 11116 14822 :=
  horiz j101_1774 j101_1775

theorem j101_1777 : Rect 2 34 53 54 7411 14822 :=
  horiz j101_1773 j101_1776

theorem j101_1778 : Rect 2 34 53 54 1 14822 :=
  horiz j101_1770 j101_1777

theorem b101_53_54 : Done 2 34 [⟨53,54,14821,0⟩] :=
  one (R := 14821) j101_1778

theorem j101_1780 : Rect 2 34 54 55 1 1802 :=
  horiz r101_1712 r101_1713

theorem j101_1781 : Rect 2 34 54 55 1802 3604 :=
  horiz r101_1714 r101_1715

theorem j101_1782 : Rect 2 34 54 55 1 3604 :=
  horiz j101_1780 j101_1781

theorem j101_1783 : Rect 2 34 54 55 3604 5406 :=
  horiz r101_1716 r101_1717

theorem j101_1784 : Rect 2 34 54 55 5406 7208 :=
  horiz r101_1718 r101_1719

theorem j101_1785 : Rect 2 34 54 55 3604 7208 :=
  horiz j101_1783 j101_1784

theorem j101_1786 : Rect 2 34 54 55 1 7208 :=
  horiz j101_1782 j101_1785

theorem j101_1787 : Rect 2 34 54 55 7208 9010 :=
  horiz r101_1720 r101_1721

theorem j101_1788 : Rect 2 34 54 55 9010 10812 :=
  horiz r101_1722 r101_1723

theorem j101_1789 : Rect 2 34 54 55 7208 10812 :=
  horiz j101_1787 j101_1788

theorem j101_1790 : Rect 2 34 54 55 10812 12614 :=
  horiz r101_1724 r101_1725

theorem j101_1791 : Rect 2 34 54 55 12614 14416 :=
  horiz r101_1726 r101_1727

theorem j101_1792 : Rect 2 34 54 55 10812 14416 :=
  horiz j101_1790 j101_1791

theorem j101_1793 : Rect 2 34 54 55 7208 14416 :=
  horiz j101_1789 j101_1792

theorem j101_1794 : Rect 2 34 54 55 1 14416 :=
  horiz j101_1786 j101_1793

theorem b101_54_55 : Done 2 34 [⟨54,55,14415,0⟩] :=
  one (R := 14415) j101_1794

theorem b101_53_55 : Done 2 34 [⟨53,54,14821,0⟩,⟨54,55,14415,0⟩] :=
  join b101_53_54 b101_54_55

theorem b101_51_55 : Done 2 34 [⟨51,52,16144,0⟩,⟨52,53,15685,0⟩,⟨53,54,14821,0⟩,⟨54,55,14415,0⟩] :=
  join b101_51_53 b101_53_55

theorem j101_1798 : Rect 2 34 55 56 1 1707 :=
  horiz r101_1728 r101_1729

theorem j101_1799 : Rect 2 34 55 56 1707 3413 :=
  horiz r101_1730 r101_1731

theorem j101_1800 : Rect 2 34 55 56 1 3413 :=
  horiz j101_1798 j101_1799

theorem j101_1801 : Rect 2 34 55 56 3413 5119 :=
  horiz r101_1732 r101_1733

theorem j101_1802 : Rect 2 34 55 56 5119 6826 :=
  horiz r101_1734 r101_1735

theorem j101_1803 : Rect 2 34 55 56 3413 6826 :=
  horiz j101_1801 j101_1802

theorem j101_1804 : Rect 2 34 55 56 1 6826 :=
  horiz j101_1800 j101_1803

theorem j101_1805 : Rect 2 34 55 56 6826 8532 :=
  horiz r101_1736 r101_1737

theorem j101_1806 : Rect 2 34 55 56 8532 10238 :=
  horiz r101_1738 r101_1739

theorem j101_1807 : Rect 2 34 55 56 6826 10238 :=
  horiz j101_1805 j101_1806

theorem j101_1808 : Rect 2 34 55 56 10238 11944 :=
  horiz r101_1740 r101_1741

theorem j101_1809 : Rect 2 34 55 56 11944 13651 :=
  horiz r101_1742 r101_1743

theorem j101_1810 : Rect 2 34 55 56 10238 13651 :=
  horiz j101_1808 j101_1809

theorem j101_1811 : Rect 2 34 55 56 6826 13651 :=
  horiz j101_1807 j101_1810

theorem j101_1812 : Rect 2 34 55 56 1 13651 :=
  horiz j101_1804 j101_1811

theorem b101_55_56 : Done 2 34 [⟨55,56,13650,0⟩] :=
  one (R := 13650) j101_1812

theorem j101_1814 : Rect 2 34 56 57 1 1662 :=
  horiz r101_1744 r101_1745

theorem j101_1815 : Rect 2 34 56 57 1662 3323 :=
  horiz r101_1746 r101_1747

theorem j101_1816 : Rect 2 34 56 57 1 3323 :=
  horiz j101_1814 j101_1815

theorem j101_1817 : Rect 2 34 56 57 3323 4984 :=
  horiz r101_1748 r101_1749

theorem j101_1818 : Rect 2 34 56 57 4984 6645 :=
  horiz r101_1750 r101_1751

theorem j101_1819 : Rect 2 34 56 57 3323 6645 :=
  horiz j101_1817 j101_1818

theorem j101_1820 : Rect 2 34 56 57 1 6645 :=
  horiz j101_1816 j101_1819

theorem j101_1821 : Rect 2 34 56 57 6645 8306 :=
  horiz r101_1752 r101_1753

theorem j101_1822 : Rect 2 34 56 57 8306 9967 :=
  horiz r101_1754 r101_1755

theorem j101_1823 : Rect 2 34 56 57 6645 9967 :=
  horiz j101_1821 j101_1822

theorem j101_1824 : Rect 2 34 56 57 9967 11628 :=
  horiz r101_1756 r101_1757

theorem j101_1825 : Rect 2 34 56 57 11628 13290 :=
  horiz r101_1758 r101_1759

theorem j101_1826 : Rect 2 34 56 57 9967 13290 :=
  horiz j101_1824 j101_1825

theorem j101_1827 : Rect 2 34 56 57 6645 13290 :=
  horiz j101_1823 j101_1826

theorem j101_1828 : Rect 2 34 56 57 1 13290 :=
  horiz j101_1820 j101_1827

theorem b101_56_57 : Done 2 34 [⟨56,57,13289,0⟩] :=
  one (R := 13289) j101_1828

theorem b101_55_57 : Done 2 34 [⟨55,56,13650,0⟩,⟨56,57,13289,0⟩] :=
  join b101_55_56 b101_56_57

theorem j101_1831 : Rect 2 34 57 58 1 1577 :=
  horiz r101_1760 r101_1761

theorem j101_1832 : Rect 2 34 57 58 1577 3153 :=
  horiz r101_1762 r101_1763

theorem j101_1833 : Rect 2 34 57 58 1 3153 :=
  horiz j101_1831 j101_1832

theorem j101_1834 : Rect 2 34 57 58 3153 4729 :=
  horiz r101_1764 r101_1765

theorem j101_1835 : Rect 2 34 57 58 4729 6305 :=
  horiz r101_1766 r101_1767

theorem j101_1836 : Rect 2 34 57 58 3153 6305 :=
  horiz j101_1834 j101_1835

theorem j101_1837 : Rect 2 34 57 58 1 6305 :=
  horiz j101_1833 j101_1836

theorem j101_1838 : Rect 2 34 57 58 6305 7881 :=
  horiz r101_1768 r101_1769

theorem j101_1839 : Rect 2 34 57 58 7881 9457 :=
  horiz r101_1770 r101_1771

theorem j101_1840 : Rect 2 34 57 58 6305 9457 :=
  horiz j101_1838 j101_1839

theorem j101_1841 : Rect 2 34 57 58 9457 11033 :=
  horiz r101_1772 r101_1773

theorem j101_1842 : Rect 2 34 57 58 11033 12609 :=
  horiz r101_1774 r101_1775

theorem j101_1843 : Rect 2 34 57 58 9457 12609 :=
  horiz j101_1841 j101_1842

theorem j101_1844 : Rect 2 34 57 58 6305 12609 :=
  horiz j101_1840 j101_1843

theorem j101_1845 : Rect 2 34 57 58 1 12609 :=
  horiz j101_1837 j101_1844

theorem b101_57_58 : Done 2 34 [⟨57,58,12608,0⟩] :=
  one (R := 12608) j101_1845

theorem j101_1847 : Rect 2 34 58 59 1 3072 :=
  horiz r101_1776 r101_1777

theorem j101_1848 : Rect 2 34 58 59 3072 6144 :=
  horiz r101_1778 r101_1779

theorem j101_1849 : Rect 2 34 58 59 1 6144 :=
  horiz j101_1847 j101_1848

theorem j101_1850 : Rect 2 34 58 59 6144 9215 :=
  horiz r101_1780 r101_1781

theorem j101_1851 : Rect 2 34 58 59 9215 12287 :=
  horiz r101_1782 r101_1783

theorem j101_1852 : Rect 2 34 58 59 6144 12287 :=
  horiz j101_1850 j101_1851

theorem j101_1853 : Rect 2 34 58 59 1 12287 :=
  horiz j101_1849 j101_1852

theorem b101_58_59 : Done 2 34 [⟨58,59,12286,0⟩] :=
  one (R := 12286) j101_1853

theorem j101_1855 : Rect 2 34 59 60 1 2920 :=
  horiz r101_1784 r101_1785

theorem j101_1856 : Rect 2 34 59 60 2920 5839 :=
  horiz r101_1786 r101_1787

theorem j101_1857 : Rect 2 34 59 60 1 5839 :=
  horiz j101_1855 j101_1856

theorem j101_1858 : Rect 2 34 59 60 5839 8758 :=
  horiz r101_1788 r101_1789

theorem j101_1859 : Rect 2 34 59 60 8758 11678 :=
  horiz r101_1790 r101_1791

theorem j101_1860 : Rect 2 34 59 60 5839 11678 :=
  horiz j101_1858 j101_1859

theorem j101_1861 : Rect 2 34 59 60 1 11678 :=
  horiz j101_1857 j101_1860

theorem b101_59_60 : Done 2 34 [⟨59,60,11677,0⟩] :=
  one (R := 11677) j101_1861

theorem b101_58_60 : Done 2 34 [⟨58,59,12286,0⟩,⟨59,60,11677,0⟩] :=
  join b101_58_59 b101_59_60

theorem b101_57_60 : Done 2 34 [⟨57,58,12608,0⟩,⟨58,59,12286,0⟩,⟨59,60,11677,0⟩] :=
  join b101_57_58 b101_58_60

theorem b101_55_60 : Done 2 34 [⟨55,56,13650,0⟩,⟨56,57,13289,0⟩,⟨57,58,12608,0⟩,⟨58,59,12286,0⟩,⟨59,60,11677,0⟩] :=
  join b101_55_57 b101_57_60

theorem b101_51_60 : Done 2 34 [⟨51,52,16144,0⟩,⟨52,53,15685,0⟩,⟨53,54,14821,0⟩,⟨54,55,14415,0⟩,⟨55,56,13650,0⟩,⟨56,57,13289,0⟩,⟨57,58,12608,0⟩,⟨58,59,12286,0⟩,⟨59,60,11677,0⟩] :=
  join b101_51_55 b101_55_60

theorem j101_1867 : Rect 2 34 60 61 1 2848 :=
  horiz r101_1792 r101_1793

theorem j101_1868 : Rect 2 34 60 61 2848 5695 :=
  horiz r101_1794 r101_1795

theorem j101_1869 : Rect 2 34 60 61 1 5695 :=
  horiz j101_1867 j101_1868

theorem j101_1870 : Rect 2 34 60 61 5695 8542 :=
  horiz r101_1796 r101_1797

theorem j101_1871 : Rect 2 34 60 61 8542 11389 :=
  horiz r101_1798 r101_1799

theorem j101_1872 : Rect 2 34 60 61 5695 11389 :=
  horiz j101_1870 j101_1871

theorem j101_1873 : Rect 2 34 60 61 1 11389 :=
  horiz j101_1869 j101_1872

theorem b101_60_61 : Done 2 34 [⟨60,61,11388,0⟩] :=
  one (R := 11388) j101_1873

theorem j101_1875 : Rect 2 34 61 62 1 2711 :=
  horiz r101_1800 r101_1801

theorem j101_1876 : Rect 2 34 61 62 2711 5422 :=
  horiz r101_1802 r101_1803

theorem j101_1877 : Rect 2 34 61 62 1 5422 :=
  horiz j101_1875 j101_1876

theorem j101_1878 : Rect 2 34 61 62 5422 8132 :=
  horiz r101_1804 r101_1805

theorem j101_1879 : Rect 2 34 61 62 8132 10843 :=
  horiz r101_1806 r101_1807

theorem j101_1880 : Rect 2 34 61 62 5422 10843 :=
  horiz j101_1878 j101_1879

theorem j101_1881 : Rect 2 34 61 62 1 10843 :=
  horiz j101_1877 j101_1880

theorem b101_61_62 : Done 2 34 [⟨61,62,10842,0⟩] :=
  one (R := 10842) j101_1881

theorem b101_60_62 : Done 2 34 [⟨60,61,11388,0⟩,⟨61,62,10842,0⟩] :=
  join b101_60_61 b101_61_62

theorem j101_1884 : Rect 2 34 62 63 1 2646 :=
  horiz r101_1808 r101_1809

theorem j101_1885 : Rect 2 34 62 63 2646 5292 :=
  horiz r101_1810 r101_1811

theorem j101_1886 : Rect 2 34 62 63 1 5292 :=
  horiz j101_1884 j101_1885

theorem j101_1887 : Rect 2 34 62 63 5292 7938 :=
  horiz r101_1812 r101_1813

theorem j101_1888 : Rect 2 34 62 63 7938 10584 :=
  horiz r101_1814 r101_1815

theorem j101_1889 : Rect 2 34 62 63 5292 10584 :=
  horiz j101_1887 j101_1888

theorem j101_1890 : Rect 2 34 62 63 1 10584 :=
  horiz j101_1886 j101_1889

theorem b101_62_63 : Done 2 34 [⟨62,63,10583,0⟩] :=
  one (R := 10583) j101_1890

theorem j101_1892 : Rect 2 34 63 64 1 2523 :=
  horiz r101_1816 r101_1817

theorem j101_1893 : Rect 2 34 63 64 2523 5046 :=
  horiz r101_1818 r101_1819

theorem j101_1894 : Rect 2 34 63 64 1 5046 :=
  horiz j101_1892 j101_1893

theorem j101_1895 : Rect 2 34 63 64 5046 7569 :=
  horiz r101_1820 r101_1821

theorem j101_1896 : Rect 2 34 63 64 7569 10092 :=
  horiz r101_1822 r101_1823

theorem j101_1897 : Rect 2 34 63 64 5046 10092 :=
  horiz j101_1895 j101_1896

theorem j101_1898 : Rect 2 34 63 64 1 10092 :=
  horiz j101_1894 j101_1897

theorem b101_63_64 : Done 2 34 [⟨63,64,10091,0⟩] :=
  one (R := 10091) j101_1898

theorem b101_62_64 : Done 2 34 [⟨62,63,10583,0⟩,⟨63,64,10091,0⟩] :=
  join b101_62_63 b101_63_64

theorem b101_60_64 : Done 2 34 [⟨60,61,11388,0⟩,⟨61,62,10842,0⟩,⟨62,63,10583,0⟩,⟨63,64,10091,0⟩] :=
  join b101_60_62 b101_62_64

theorem j101_1902 : Rect 2 34 64 65 1 2465 :=
  horiz r101_1824 r101_1825

theorem j101_1903 : Rect 2 34 64 65 2465 4929 :=
  horiz r101_1826 r101_1827

theorem j101_1904 : Rect 2 34 64 65 1 4929 :=
  horiz j101_1902 j101_1903

theorem j101_1905 : Rect 2 34 64 65 4929 7393 :=
  horiz r101_1828 r101_1829

theorem j101_1906 : Rect 2 34 64 65 7393 9858 :=
  horiz r101_1830 r101_1831

theorem j101_1907 : Rect 2 34 64 65 4929 9858 :=
  horiz j101_1905 j101_1906

theorem j101_1908 : Rect 2 34 64 65 1 9858 :=
  horiz j101_1904 j101_1907

theorem b101_64_65 : Done 2 34 [⟨64,65,9857,0⟩] :=
  one (R := 9857) j101_1908

theorem j101_1910 : Rect 2 34 65 66 1 2354 :=
  horiz r101_1832 r101_1833

theorem j101_1911 : Rect 2 34 65 66 2354 4707 :=
  horiz r101_1834 r101_1835

theorem j101_1912 : Rect 2 34 65 66 1 4707 :=
  horiz j101_1910 j101_1911

theorem j101_1913 : Rect 2 34 65 66 4707 7060 :=
  horiz r101_1836 r101_1837

theorem j101_1914 : Rect 2 34 65 66 7060 9413 :=
  horiz r101_1838 r101_1839

theorem j101_1915 : Rect 2 34 65 66 4707 9413 :=
  horiz j101_1913 j101_1914

theorem j101_1916 : Rect 2 34 65 66 1 9413 :=
  horiz j101_1912 j101_1915

theorem b101_65_66 : Done 2 34 [⟨65,66,9412,0⟩] :=
  one (R := 9412) j101_1916

theorem b101_64_66 : Done 2 34 [⟨64,65,9857,0⟩,⟨65,66,9412,0⟩] :=
  join b101_64_65 b101_65_66

theorem j101_1919 : Rect 2 34 66 67 1 2301 :=
  horiz r101_1840 r101_1841

theorem j101_1920 : Rect 2 34 66 67 2301 4601 :=
  horiz r101_1842 r101_1843

theorem j101_1921 : Rect 2 34 66 67 1 4601 :=
  horiz j101_1919 j101_1920

theorem j101_1922 : Rect 2 34 66 67 4601 6901 :=
  horiz r101_1844 r101_1845

theorem j101_1923 : Rect 2 34 66 67 6901 9202 :=
  horiz r101_1846 r101_1847

theorem j101_1924 : Rect 2 34 66 67 4601 9202 :=
  horiz j101_1922 j101_1923

theorem j101_1925 : Rect 2 34 66 67 1 9202 :=
  horiz j101_1921 j101_1924

theorem b101_66_67 : Done 2 34 [⟨66,67,9201,0⟩] :=
  one (R := 9201) j101_1925

theorem j101_1927 : Rect 2 34 67 68 1 2200 :=
  horiz r101_1848 r101_1849

theorem j101_1928 : Rect 2 34 67 68 2200 4400 :=
  horiz r101_1850 r101_1851

theorem j101_1929 : Rect 2 34 67 68 1 4400 :=
  horiz j101_1927 j101_1928

theorem j101_1930 : Rect 2 34 67 68 4400 6599 :=
  horiz r101_1852 r101_1853

theorem j101_1931 : Rect 2 34 67 68 6599 8799 :=
  horiz r101_1854 r101_1855

theorem j101_1932 : Rect 2 34 67 68 4400 8799 :=
  horiz j101_1930 j101_1931

theorem j101_1933 : Rect 2 34 67 68 1 8799 :=
  horiz j101_1929 j101_1932

theorem b101_67_68 : Done 2 34 [⟨67,68,8798,0⟩] :=
  one (R := 8798) j101_1933

theorem j101_1935 : Rect 2 34 68 69 1 2152 :=
  horiz r101_1856 r101_1857

theorem j101_1936 : Rect 2 34 68 69 2152 4304 :=
  horiz r101_1858 r101_1859

theorem j101_1937 : Rect 2 34 68 69 1 4304 :=
  horiz j101_1935 j101_1936

theorem j101_1938 : Rect 2 34 68 69 4304 6455 :=
  horiz r101_1860 r101_1861

theorem j101_1939 : Rect 2 34 68 69 6455 8607 :=
  horiz r101_1862 r101_1863

theorem j101_1940 : Rect 2 34 68 69 4304 8607 :=
  horiz j101_1938 j101_1939

theorem j101_1941 : Rect 2 34 68 69 1 8607 :=
  horiz j101_1937 j101_1940

theorem b101_68_69 : Done 2 34 [⟨68,69,8606,0⟩] :=
  one (R := 8606) j101_1941

theorem b101_67_69 : Done 2 34 [⟨67,68,8798,0⟩,⟨68,69,8606,0⟩] :=
  join b101_67_68 b101_68_69

theorem b101_66_69 : Done 2 34 [⟨66,67,9201,0⟩,⟨67,68,8798,0⟩,⟨68,69,8606,0⟩] :=
  join b101_66_67 b101_67_69

theorem b101_64_69 : Done 2 34 [⟨64,65,9857,0⟩,⟨65,66,9412,0⟩,⟨66,67,9201,0⟩,⟨67,68,8798,0⟩,⟨68,69,8606,0⟩] :=
  join b101_64_66 b101_66_69

theorem b101_60_69 : Done 2 34 [⟨60,61,11388,0⟩,⟨61,62,10842,0⟩,⟨62,63,10583,0⟩,⟨63,64,10091,0⟩,⟨64,65,9857,0⟩,⟨65,66,9412,0⟩,⟨66,67,9201,0⟩,⟨67,68,8798,0⟩,⟨68,69,8606,0⟩] :=
  join b101_60_64 b101_64_69

theorem b101_51_69 : Done 2 34 [⟨51,52,16144,0⟩,⟨52,53,15685,0⟩,⟨53,54,14821,0⟩,⟨54,55,14415,0⟩,⟨55,56,13650,0⟩,⟨56,57,13289,0⟩,⟨57,58,12608,0⟩,⟨58,59,12286,0⟩,⟨59,60,11677,0⟩,⟨60,61,11388,0⟩,⟨61,62,10842,0⟩,⟨62,63,10583,0⟩,⟨63,64,10091,0⟩,⟨64,65,9857,0⟩,⟨65,66,9412,0⟩,⟨66,67,9201,0⟩,⟨67,68,8798,0⟩,⟨68,69,8606,0⟩] :=
  join b101_51_60 b101_60_69

theorem b101_34_69 : Done 2 34 [⟨34,35,40492,0⟩,⟨35,36,37166,0⟩,⟨36,37,35649,0⟩,⟨37,38,32872,0⟩,⟨38,39,31600,0⟩,⟨39,40,29260,0⟩,⟨40,41,28183,0⟩,⟨41,42,26194,0⟩,⟨42,43,25275,0⟩,⟨43,44,23572,0⟩,⟨44,45,22782,0⟩,⟨45,46,21312,0⟩,⟨46,47,20628,0⟩,⟨47,48,19353,0⟩,⟨48,49,18757,0⟩,⟨49,50,17643,0⟩,⟨50,51,17122,0⟩,⟨51,52,16144,0⟩,⟨52,53,15685,0⟩,⟨53,54,14821,0⟩,⟨54,55,14415,0⟩,⟨55,56,13650,0⟩,⟨56,57,13289,0⟩,⟨57,58,12608,0⟩,⟨58,59,12286,0⟩,⟨59,60,11677,0⟩,⟨60,61,11388,0⟩,⟨61,62,10842,0⟩,⟨62,63,10583,0⟩,⟨63,64,10091,0⟩,⟨64,65,9857,0⟩,⟨65,66,9412,0⟩,⟨66,67,9201,0⟩,⟨67,68,8798,0⟩,⟨68,69,8606,0⟩] :=
  join b101_34_51 b101_51_69

theorem b101_0_69 : Done 2 34 [⟨0,1,1368549052,1553043⟩,⟨1,2,36608156,694542⟩,⟨2,3,17170770,586995⟩,⟨3,4,6210503,468260⟩,⟨4,5,4264693,430736⟩,⟨5,6,2332116,376668⟩,⟨6,7,1815786,356292⟩,⟨7,8,1181334,323831⟩,⟨8,9,979253,310608⟩,⟨9,10,701237,288392⟩,⟨10,11,603526,278934⟩,⟨11,12,459311,262512⟩,⟨12,13,405327,255318⟩,⟨13,14,321733,242544⟩,⟨14,15,289038,236836⟩,⟨15,16,236613,226534⟩,⟨16,17,215436,221863⟩,⟨17,18,180567,213326⟩,⟨18,19,166128,0⟩,⟨19,20,141854,0⟩,⟨20,21,131603,0⟩,⟨21,22,114078,0⟩,⟨22,23,106559,0⟩,⟨23,24,93525,0⟩,⟨24,25,87858,0⟩,⟨25,26,77921,0⟩,⟨26,27,73552,0⟩,⟨27,28,65816,0⟩,⟨28,29,62383,0⟩,⟨29,30,56251,0⟩,⟨30,31,53507,0⟩,⟨31,32,48571,0⟩,⟨32,33,46347,0⟩,⟨33,34,42319,0⟩,⟨34,35,40492,0⟩,⟨35,36,37166,0⟩,⟨36,37,35649,0⟩,⟨37,38,32872,0⟩,⟨38,39,31600,0⟩,⟨39,40,29260,0⟩,⟨40,41,28183,0⟩,⟨41,42,26194,0⟩,⟨42,43,25275,0⟩,⟨43,44,23572,0⟩,⟨44,45,22782,0⟩,⟨45,46,21312,0⟩,⟨46,47,20628,0⟩,⟨47,48,19353,0⟩,⟨48,49,18757,0⟩,⟨49,50,17643,0⟩,⟨50,51,17122,0⟩,⟨51,52,16144,0⟩,⟨52,53,15685,0⟩,⟨53,54,14821,0⟩,⟨54,55,14415,0⟩,⟨55,56,13650,0⟩,⟨56,57,13289,0⟩,⟨57,58,12608,0⟩,⟨58,59,12286,0⟩,⟨59,60,11677,0⟩,⟨60,61,11388,0⟩,⟨61,62,10842,0⟩,⟨62,63,10583,0⟩,⟨63,64,10091,0⟩,⟨64,65,9857,0⟩,⟨65,66,9412,0⟩,⟨66,67,9201,0⟩,⟨67,68,8798,0⟩,⟨68,69,8606,0⟩] :=
  join b101_0_34 b101_34_69

theorem j101_1950 : Rect 2 34 69 70 1 2061 :=
  horiz r101_1864 r101_1865

theorem j101_1951 : Rect 2 34 69 70 2061 4121 :=
  horiz r101_1866 r101_1867

theorem j101_1952 : Rect 2 34 69 70 1 4121 :=
  horiz j101_1950 j101_1951

theorem j101_1953 : Rect 2 34 69 70 4121 6181 :=
  horiz r101_1868 r101_1869

theorem j101_1954 : Rect 2 34 69 70 6181 8241 :=
  horiz r101_1870 r101_1871

theorem j101_1955 : Rect 2 34 69 70 4121 8241 :=
  horiz j101_1953 j101_1954

theorem j101_1956 : Rect 2 34 69 70 1 8241 :=
  horiz j101_1952 j101_1955

theorem b101_69_70 : Done 2 34 [⟨69,70,8240,0⟩] :=
  one (R := 8240) j101_1956

theorem j101_1958 : Rect 2 34 70 71 1 2017 :=
  horiz r101_1872 r101_1873

theorem j101_1959 : Rect 2 34 70 71 2017 4033 :=
  horiz r101_1874 r101_1875

theorem j101_1960 : Rect 2 34 70 71 1 4033 :=
  horiz j101_1958 j101_1959

theorem j101_1961 : Rect 2 34 70 71 4033 6049 :=
  horiz r101_1876 r101_1877

theorem j101_1962 : Rect 2 34 70 71 6049 8066 :=
  horiz r101_1878 r101_1879

theorem j101_1963 : Rect 2 34 70 71 4033 8066 :=
  horiz j101_1961 j101_1962

theorem j101_1964 : Rect 2 34 70 71 1 8066 :=
  horiz j101_1960 j101_1963

theorem b101_70_71 : Done 2 34 [⟨70,71,8065,0⟩] :=
  one (R := 8065) j101_1964

theorem b101_69_71 : Done 2 34 [⟨69,70,8240,0⟩,⟨70,71,8065,0⟩] :=
  join b101_69_70 b101_70_71

theorem j101_1967 : Rect 2 34 71 72 1 1933 :=
  horiz r101_1880 r101_1881

theorem j101_1968 : Rect 2 34 71 72 1933 3866 :=
  horiz r101_1882 r101_1883

theorem j101_1969 : Rect 2 34 71 72 1 3866 :=
  horiz j101_1967 j101_1968

theorem j101_1970 : Rect 2 34 71 72 3866 5799 :=
  horiz r101_1884 r101_1885

theorem j101_1971 : Rect 2 34 71 72 5799 7732 :=
  horiz r101_1886 r101_1887

theorem j101_1972 : Rect 2 34 71 72 3866 7732 :=
  horiz j101_1970 j101_1971

theorem j101_1973 : Rect 2 34 71 72 1 7732 :=
  horiz j101_1969 j101_1972

theorem b101_71_72 : Done 2 34 [⟨71,72,7731,0⟩] :=
  one (R := 7731) j101_1973

theorem j101_1975 : Rect 2 34 72 73 1 1894 :=
  horiz r101_1888 r101_1889

theorem j101_1976 : Rect 2 34 72 73 1894 3787 :=
  horiz r101_1890 r101_1891

theorem j101_1977 : Rect 2 34 72 73 1 3787 :=
  horiz j101_1975 j101_1976

theorem j101_1978 : Rect 2 34 72 73 3787 5680 :=
  horiz r101_1892 r101_1893

theorem j101_1979 : Rect 2 34 72 73 5680 7573 :=
  horiz r101_1894 r101_1895

theorem j101_1980 : Rect 2 34 72 73 3787 7573 :=
  horiz j101_1978 j101_1979

theorem j101_1981 : Rect 2 34 72 73 1 7573 :=
  horiz j101_1977 j101_1980

theorem b101_72_73 : Done 2 34 [⟨72,73,7572,0⟩] :=
  one (R := 7572) j101_1981

theorem b101_71_73 : Done 2 34 [⟨71,72,7731,0⟩,⟨72,73,7572,0⟩] :=
  join b101_71_72 b101_72_73

theorem b101_69_73 : Done 2 34 [⟨69,70,8240,0⟩,⟨70,71,8065,0⟩,⟨71,72,7731,0⟩,⟨72,73,7572,0⟩] :=
  join b101_69_71 b101_71_73

theorem j101_1985 : Rect 2 34 73 74 1 1817 :=
  horiz r101_1896 r101_1897

theorem j101_1986 : Rect 2 34 73 74 1817 3634 :=
  horiz r101_1898 r101_1899

theorem j101_1987 : Rect 2 34 73 74 1 3634 :=
  horiz j101_1985 j101_1986

theorem j101_1988 : Rect 2 34 73 74 3634 5451 :=
  horiz r101_1900 r101_1901

theorem j101_1989 : Rect 2 34 73 74 5451 7268 :=
  horiz r101_1902 r101_1903

theorem j101_1990 : Rect 2 34 73 74 3634 7268 :=
  horiz j101_1988 j101_1989

theorem j101_1991 : Rect 2 34 73 74 1 7268 :=
  horiz j101_1987 j101_1990

theorem b101_73_74 : Done 2 34 [⟨73,74,7267,0⟩] :=
  one (R := 7267) j101_1991

theorem j101_1993 : Rect 2 34 74 75 1 1781 :=
  horiz r101_1904 r101_1905

theorem j101_1994 : Rect 2 34 74 75 1781 3561 :=
  horiz r101_1906 r101_1907

theorem j101_1995 : Rect 2 34 74 75 1 3561 :=
  horiz j101_1993 j101_1994

theorem j101_1996 : Rect 2 34 74 75 3561 5341 :=
  horiz r101_1908 r101_1909

theorem j101_1997 : Rect 2 34 74 75 5341 7122 :=
  horiz r101_1910 r101_1911

theorem j101_1998 : Rect 2 34 74 75 3561 7122 :=
  horiz j101_1996 j101_1997

theorem j101_1999 : Rect 2 34 74 75 1 7122 :=
  horiz j101_1995 j101_1998

theorem b101_74_75 : Done 2 34 [⟨74,75,7121,0⟩] :=
  one (R := 7121) j101_1999

theorem b101_73_75 : Done 2 34 [⟨73,74,7267,0⟩,⟨74,75,7121,0⟩] :=
  join b101_73_74 b101_74_75

theorem j101_2002 : Rect 2 34 75 76 1 1711 :=
  horiz r101_1912 r101_1913

theorem j101_2003 : Rect 2 34 75 76 1711 3422 :=
  horiz r101_1914 r101_1915

theorem j101_2004 : Rect 2 34 75 76 1 3422 :=
  horiz j101_2002 j101_2003

theorem j101_2005 : Rect 2 34 75 76 3422 5132 :=
  horiz r101_1916 r101_1917

theorem j101_2006 : Rect 2 34 75 76 5132 6843 :=
  horiz r101_1918 r101_1919

theorem j101_2007 : Rect 2 34 75 76 3422 6843 :=
  horiz j101_2005 j101_2006

theorem j101_2008 : Rect 2 34 75 76 1 6843 :=
  horiz j101_2004 j101_2007

theorem b101_75_76 : Done 2 34 [⟨75,76,6842,0⟩] :=
  one (R := 6842) j101_2008

theorem j101_2010 : Rect 2 34 76 77 1 1678 :=
  horiz r101_1920 r101_1921

theorem j101_2011 : Rect 2 34 76 77 1678 3355 :=
  horiz r101_1922 r101_1923

theorem j101_2012 : Rect 2 34 76 77 1 3355 :=
  horiz j101_2010 j101_2011

theorem j101_2013 : Rect 2 34 76 77 3355 5032 :=
  horiz r101_1924 r101_1925

theorem j101_2014 : Rect 2 34 76 77 5032 6709 :=
  horiz r101_1926 r101_1927

theorem j101_2015 : Rect 2 34 76 77 3355 6709 :=
  horiz j101_2013 j101_2014

theorem j101_2016 : Rect 2 34 76 77 1 6709 :=
  horiz j101_2012 j101_2015

theorem b101_76_77 : Done 2 34 [⟨76,77,6708,0⟩] :=
  one (R := 6708) j101_2016

theorem b101_75_77 : Done 2 34 [⟨75,76,6842,0⟩,⟨76,77,6708,0⟩] :=
  join b101_75_76 b101_76_77

theorem b101_73_77 : Done 2 34 [⟨73,74,7267,0⟩,⟨74,75,7121,0⟩,⟨75,76,6842,0⟩,⟨76,77,6708,0⟩] :=
  join b101_73_75 b101_75_77

theorem b101_69_77 : Done 2 34 [⟨69,70,8240,0⟩,⟨70,71,8065,0⟩,⟨71,72,7731,0⟩,⟨72,73,7572,0⟩,⟨73,74,7267,0⟩,⟨74,75,7121,0⟩,⟨75,76,6842,0⟩,⟨76,77,6708,0⟩] :=
  join b101_69_73 b101_73_77

theorem j101_2021 : Rect 2 34 77 78 1 1614 :=
  horiz r101_1928 r101_1929

theorem j101_2022 : Rect 2 34 77 78 1614 3227 :=
  horiz r101_1930 r101_1931

theorem j101_2023 : Rect 2 34 77 78 1 3227 :=
  horiz j101_2021 j101_2022

theorem j101_2024 : Rect 2 34 77 78 3227 4840 :=
  horiz r101_1932 r101_1933

theorem j101_2025 : Rect 2 34 77 78 4840 6453 :=
  horiz r101_1934 r101_1935

theorem j101_2026 : Rect 2 34 77 78 3227 6453 :=
  horiz j101_2024 j101_2025

theorem j101_2027 : Rect 2 34 77 78 1 6453 :=
  horiz j101_2023 j101_2026

theorem b101_77_78 : Done 2 34 [⟨77,78,6452,0⟩] :=
  one (R := 6452) j101_2027

theorem j101_2029 : Rect 2 34 78 79 1 1583 :=
  horiz r101_1936 r101_1937

theorem j101_2030 : Rect 2 34 78 79 1583 3165 :=
  horiz r101_1938 r101_1939

theorem j101_2031 : Rect 2 34 78 79 1 3165 :=
  horiz j101_2029 j101_2030

theorem j101_2032 : Rect 2 34 78 79 3165 4747 :=
  horiz r101_1940 r101_1941

theorem j101_2033 : Rect 2 34 78 79 4747 6330 :=
  horiz r101_1942 r101_1943

theorem j101_2034 : Rect 2 34 78 79 3165 6330 :=
  horiz j101_2032 j101_2033

theorem j101_2035 : Rect 2 34 78 79 1 6330 :=
  horiz j101_2031 j101_2034

theorem b101_78_79 : Done 2 34 [⟨78,79,6329,0⟩] :=
  one (R := 6329) j101_2035

theorem b101_77_79 : Done 2 34 [⟨77,78,6452,0⟩,⟨78,79,6329,0⟩] :=
  join b101_77_78 b101_78_79

theorem j101_2038 : Rect 2 34 79 80 1 3047 :=
  horiz r101_1944 r101_1945

theorem j101_2039 : Rect 2 34 79 80 3047 6094 :=
  horiz r101_1946 r101_1947

theorem j101_2040 : Rect 2 34 79 80 1 6094 :=
  horiz j101_2038 j101_2039

theorem b101_79_80 : Done 2 34 [⟨79,80,6093,0⟩] :=
  one (R := 6093) j101_2040

theorem j101_2042 : Rect 2 34 80 81 1 2991 :=
  horiz r101_1948 r101_1949

theorem j101_2043 : Rect 2 34 80 81 2991 5981 :=
  horiz r101_1950 r101_1951

theorem j101_2044 : Rect 2 34 80 81 1 5981 :=
  horiz j101_2042 j101_2043

theorem b101_80_81 : Done 2 34 [⟨80,81,5980,0⟩] :=
  one (R := 5980) j101_2044

theorem b101_79_81 : Done 2 34 [⟨79,80,6093,0⟩,⟨80,81,5980,0⟩] :=
  join b101_79_80 b101_80_81

theorem b101_77_81 : Done 2 34 [⟨77,78,6452,0⟩,⟨78,79,6329,0⟩,⟨79,80,6093,0⟩,⟨80,81,5980,0⟩] :=
  join b101_77_79 b101_79_81

theorem j101_2048 : Rect 2 34 81 82 1 2882 :=
  horiz r101_1952 r101_1953

theorem j101_2049 : Rect 2 34 81 82 2882 5763 :=
  horiz r101_1954 r101_1955

theorem j101_2050 : Rect 2 34 81 82 1 5763 :=
  horiz j101_2048 j101_2049

theorem b101_81_82 : Done 2 34 [⟨81,82,5762,0⟩] :=
  one (R := 5762) j101_2050

theorem j101_2052 : Rect 2 34 82 83 1 2830 :=
  horiz r101_1956 r101_1957

theorem j101_2053 : Rect 2 34 82 83 2830 5659 :=
  horiz r101_1958 r101_1959

theorem j101_2054 : Rect 2 34 82 83 1 5659 :=
  horiz j101_2052 j101_2053

theorem b101_82_83 : Done 2 34 [⟨82,83,5658,0⟩] :=
  one (R := 5658) j101_2054

theorem b101_81_83 : Done 2 34 [⟨81,82,5762,0⟩,⟨82,83,5658,0⟩] :=
  join b101_81_82 b101_82_83

theorem j101_2057 : Rect 2 34 83 84 1 2729 :=
  horiz r101_1960 r101_1961

theorem j101_2058 : Rect 2 34 83 84 2729 5458 :=
  horiz r101_1962 r101_1963

theorem j101_2059 : Rect 2 34 83 84 1 5458 :=
  horiz j101_2057 j101_2058

theorem b101_83_84 : Done 2 34 [⟨83,84,5457,0⟩] :=
  one (R := 5457) j101_2059

theorem j101_2061 : Rect 2 34 84 85 1 2681 :=
  horiz r101_1964 r101_1965

theorem j101_2062 : Rect 2 34 84 85 2681 5361 :=
  horiz r101_1966 r101_1967

theorem j101_2063 : Rect 2 34 84 85 1 5361 :=
  horiz j101_2061 j101_2062

theorem b101_84_85 : Done 2 34 [⟨84,85,5360,0⟩] :=
  one (R := 5360) j101_2063

theorem j101_2065 : Rect 2 34 85 86 1 2588 :=
  horiz r101_1968 r101_1969

theorem j101_2066 : Rect 2 34 85 86 2588 5176 :=
  horiz r101_1970 r101_1971

theorem j101_2067 : Rect 2 34 85 86 1 5176 :=
  horiz j101_2065 j101_2066

theorem b101_85_86 : Done 2 34 [⟨85,86,5175,0⟩] :=
  one (R := 5175) j101_2067

theorem b101_84_86 : Done 2 34 [⟨84,85,5360,0⟩,⟨85,86,5175,0⟩] :=
  join b101_84_85 b101_85_86

theorem b101_83_86 : Done 2 34 [⟨83,84,5457,0⟩,⟨84,85,5360,0⟩,⟨85,86,5175,0⟩] :=
  join b101_83_84 b101_84_86

theorem b101_81_86 : Done 2 34 [⟨81,82,5762,0⟩,⟨82,83,5658,0⟩,⟨83,84,5457,0⟩,⟨84,85,5360,0⟩,⟨85,86,5175,0⟩] :=
  join b101_81_83 b101_83_86

theorem b101_77_86 : Done 2 34 [⟨77,78,6452,0⟩,⟨78,79,6329,0⟩,⟨79,80,6093,0⟩,⟨80,81,5980,0⟩,⟨81,82,5762,0⟩,⟨82,83,5658,0⟩,⟨83,84,5457,0⟩,⟨84,85,5360,0⟩,⟨85,86,5175,0⟩] :=
  join b101_77_81 b101_81_86

theorem b101_69_86 : Done 2 34 [⟨69,70,8240,0⟩,⟨70,71,8065,0⟩,⟨71,72,7731,0⟩,⟨72,73,7572,0⟩,⟨73,74,7267,0⟩,⟨74,75,7121,0⟩,⟨75,76,6842,0⟩,⟨76,77,6708,0⟩,⟨77,78,6452,0⟩,⟨78,79,6329,0⟩,⟨79,80,6093,0⟩,⟨80,81,5980,0⟩,⟨81,82,5762,0⟩,⟨82,83,5658,0⟩,⟨83,84,5457,0⟩,⟨84,85,5360,0⟩,⟨85,86,5175,0⟩] :=
  join b101_69_77 b101_77_86

theorem j101_2074 : Rect 2 34 86 87 1 2543 :=
  horiz r101_1972 r101_1973

theorem j101_2075 : Rect 2 34 86 87 2543 5086 :=
  horiz r101_1974 r101_1975

theorem j101_2076 : Rect 2 34 86 87 1 5086 :=
  horiz j101_2074 j101_2075

theorem b101_86_87 : Done 2 34 [⟨86,87,5085,0⟩] :=
  one (R := 5085) j101_2076

theorem j101_2078 : Rect 2 34 87 88 1 2457 :=
  horiz r101_1976 r101_1977

theorem j101_2079 : Rect 2 34 87 88 2457 4914 :=
  horiz r101_1978 r101_1979

theorem j101_2080 : Rect 2 34 87 88 1 4914 :=
  horiz j101_2078 j101_2079

theorem b101_87_88 : Done 2 34 [⟨87,88,4913,0⟩] :=
  one (R := 4913) j101_2080

theorem b101_86_88 : Done 2 34 [⟨86,87,5085,0⟩,⟨87,88,4913,0⟩] :=
  join b101_86_87 b101_87_88

theorem j101_2083 : Rect 2 34 88 89 1 2416 :=
  horiz r101_1980 r101_1981

theorem j101_2084 : Rect 2 34 88 89 2416 4831 :=
  horiz r101_1982 r101_1983

theorem j101_2085 : Rect 2 34 88 89 1 4831 :=
  horiz j101_2083 j101_2084

theorem b101_88_89 : Done 2 34 [⟨88,89,4830,0⟩] :=
  one (R := 4830) j101_2085

theorem j101_2087 : Rect 2 34 89 90 1 2336 :=
  horiz r101_1984 r101_1985

theorem j101_2088 : Rect 2 34 89 90 2336 4671 :=
  horiz r101_1986 r101_1987

theorem j101_2089 : Rect 2 34 89 90 1 4671 :=
  horiz j101_2087 j101_2088

theorem b101_89_90 : Done 2 34 [⟨89,90,4670,0⟩] :=
  one (R := 4670) j101_2089

theorem b101_88_90 : Done 2 34 [⟨88,89,4830,0⟩,⟨89,90,4670,0⟩] :=
  join b101_88_89 b101_89_90

theorem b101_86_90 : Done 2 34 [⟨86,87,5085,0⟩,⟨87,88,4913,0⟩,⟨88,89,4830,0⟩,⟨89,90,4670,0⟩] :=
  join b101_86_88 b101_88_90

theorem j101_2093 : Rect 2 34 90 91 1 2297 :=
  horiz r101_1988 r101_1989

theorem j101_2094 : Rect 2 34 90 91 2297 4593 :=
  horiz r101_1990 r101_1991

theorem j101_2095 : Rect 2 34 90 91 1 4593 :=
  horiz j101_2093 j101_2094

theorem b101_90_91 : Done 2 34 [⟨90,91,4592,0⟩] :=
  one (R := 4592) j101_2095

theorem j101_2097 : Rect 2 34 91 92 1 2222 :=
  horiz r101_1992 r101_1993

theorem j101_2098 : Rect 2 34 91 92 2222 4444 :=
  horiz r101_1994 r101_1995

theorem j101_2099 : Rect 2 34 91 92 1 4444 :=
  horiz j101_2097 j101_2098

theorem b101_91_92 : Done 2 34 [⟨91,92,4443,0⟩] :=
  one (R := 4443) j101_2099

theorem b101_90_92 : Done 2 34 [⟨90,91,4592,0⟩,⟨91,92,4443,0⟩] :=
  join b101_90_91 b101_91_92

theorem j101_2102 : Rect 2 34 92 93 1 2187 :=
  horiz r101_1996 r101_1997

theorem j101_2103 : Rect 2 34 92 93 2187 4373 :=
  horiz r101_1998 r101_1999

theorem j101_2104 : Rect 2 34 92 93 1 4373 :=
  horiz j101_2102 j101_2103

theorem b101_92_93 : Done 2 34 [⟨92,93,4372,0⟩] :=
  one (R := 4372) j101_2104

theorem j101_2106 : Rect 2 34 93 94 1 2117 :=
  horiz r101_2000 r101_2001

theorem j101_2107 : Rect 2 34 93 94 2117 4234 :=
  horiz r101_2002 r101_2003

theorem j101_2108 : Rect 2 34 93 94 1 4234 :=
  horiz j101_2106 j101_2107

theorem b101_93_94 : Done 2 34 [⟨93,94,4233,0⟩] :=
  one (R := 4233) j101_2108

theorem j101_2110 : Rect 2 34 94 95 1 2084 :=
  horiz r101_2004 r101_2005

theorem j101_2111 : Rect 2 34 94 95 2084 4167 :=
  horiz r101_2006 r101_2007

theorem j101_2112 : Rect 2 34 94 95 1 4167 :=
  horiz j101_2110 j101_2111

theorem b101_94_95 : Done 2 34 [⟨94,95,4166,0⟩] :=
  one (R := 4166) j101_2112

theorem b101_93_95 : Done 2 34 [⟨93,94,4233,0⟩,⟨94,95,4166,0⟩] :=
  join b101_93_94 b101_94_95

theorem b101_92_95 : Done 2 34 [⟨92,93,4372,0⟩,⟨93,94,4233,0⟩,⟨94,95,4166,0⟩] :=
  join b101_92_93 b101_93_95

theorem b101_90_95 : Done 2 34 [⟨90,91,4592,0⟩,⟨91,92,4443,0⟩,⟨92,93,4372,0⟩,⟨93,94,4233,0⟩,⟨94,95,4166,0⟩] :=
  join b101_90_92 b101_92_95

theorem b101_86_95 : Done 2 34 [⟨86,87,5085,0⟩,⟨87,88,4913,0⟩,⟨88,89,4830,0⟩,⟨89,90,4670,0⟩,⟨90,91,4592,0⟩,⟨91,92,4443,0⟩,⟨92,93,4372,0⟩,⟨93,94,4233,0⟩,⟨94,95,4166,0⟩] :=
  join b101_86_90 b101_90_95

theorem j101_2118 : Rect 2 34 95 96 1 2019 :=
  horiz r101_2008 r101_2009

theorem j101_2119 : Rect 2 34 95 96 2019 4037 :=
  horiz r101_2010 r101_2011

theorem j101_2120 : Rect 2 34 95 96 1 4037 :=
  horiz j101_2118 j101_2119

theorem b101_95_96 : Done 2 34 [⟨95,96,4036,0⟩] :=
  one (R := 4036) j101_2120

theorem j101_2122 : Rect 2 34 96 97 1 1988 :=
  horiz r101_2012 r101_2013

theorem j101_2123 : Rect 2 34 96 97 1988 3975 :=
  horiz r101_2014 r101_2015

theorem j101_2124 : Rect 2 34 96 97 1 3975 :=
  horiz j101_2122 j101_2123

theorem b101_96_97 : Done 2 34 [⟨96,97,3974,0⟩] :=
  one (R := 3974) j101_2124

theorem b101_95_97 : Done 2 34 [⟨95,96,4036,0⟩,⟨96,97,3974,0⟩] :=
  join b101_95_96 b101_96_97

theorem j101_2127 : Rect 2 34 97 98 1 1927 :=
  horiz r101_2016 r101_2017

theorem j101_2128 : Rect 2 34 97 98 1927 3854 :=
  horiz r101_2018 r101_2019

theorem j101_2129 : Rect 2 34 97 98 1 3854 :=
  horiz j101_2127 j101_2128

theorem b101_97_98 : Done 2 34 [⟨97,98,3853,0⟩] :=
  one (R := 3853) j101_2129

theorem j101_2131 : Rect 2 34 98 99 1 1898 :=
  horiz r101_2020 r101_2021

theorem j101_2132 : Rect 2 34 98 99 1898 3795 :=
  horiz r101_2022 r101_2023

theorem j101_2133 : Rect 2 34 98 99 1 3795 :=
  horiz j101_2131 j101_2132

theorem b101_98_99 : Done 2 34 [⟨98,99,3794,0⟩] :=
  one (R := 3794) j101_2133

theorem b101_97_99 : Done 2 34 [⟨97,98,3853,0⟩,⟨98,99,3794,0⟩] :=
  join b101_97_98 b101_98_99

theorem b101_95_99 : Done 2 34 [⟨95,96,4036,0⟩,⟨96,97,3974,0⟩,⟨97,98,3853,0⟩,⟨98,99,3794,0⟩] :=
  join b101_95_97 b101_97_99

theorem j101_2137 : Rect 2 34 99 100 1 1841 :=
  horiz r101_2024 r101_2025

theorem j101_2138 : Rect 2 34 99 100 1841 3682 :=
  horiz r101_2026 r101_2027

theorem j101_2139 : Rect 2 34 99 100 1 3682 :=
  horiz j101_2137 j101_2138

theorem b101_99_100 : Done 2 34 [⟨99,100,3681,0⟩] :=
  one (R := 3681) j101_2139

theorem j101_2141 : Rect 2 34 100 101 1 1814 :=
  horiz r101_2028 r101_2029

theorem j101_2142 : Rect 2 34 100 101 1814 3627 :=
  horiz r101_2030 r101_2031

theorem j101_2143 : Rect 2 34 100 101 1 3627 :=
  horiz j101_2141 j101_2142

theorem b101_100_101 : Done 2 34 [⟨100,101,3626,0⟩] :=
  one (R := 3626) j101_2143

theorem b101_99_101 : Done 2 34 [⟨99,100,3681,0⟩,⟨100,101,3626,0⟩] :=
  join b101_99_100 b101_100_101

theorem j101_2146 : Rect 2 34 101 102 1 1761 :=
  horiz r101_2032 r101_2033

theorem j101_2147 : Rect 2 34 101 102 1761 3521 :=
  horiz r101_2034 r101_2035

theorem j101_2148 : Rect 2 34 101 102 1 3521 :=
  horiz j101_2146 j101_2147

theorem b101_101_102 : Done 2 34 [⟨101,102,3520,0⟩] :=
  one (R := 3520) j101_2148

theorem j101_2150 : Rect 2 34 102 103 1 1735 :=
  horiz r101_2036 r101_2037

theorem j101_2151 : Rect 2 34 102 103 1735 3469 :=
  horiz r101_2038 r101_2039

theorem j101_2152 : Rect 2 34 102 103 1 3469 :=
  horiz j101_2150 j101_2151

theorem b101_102_103 : Done 2 34 [⟨102,103,3468,0⟩] :=
  one (R := 3468) j101_2152

theorem j101_2154 : Rect 2 34 103 104 1 1685 :=
  horiz r101_2040 r101_2041

theorem j101_2155 : Rect 2 34 103 104 1685 3370 :=
  horiz r101_2042 r101_2043

theorem j101_2156 : Rect 2 34 103 104 1 3370 :=
  horiz j101_2154 j101_2155

theorem b101_103_104 : Done 2 34 [⟨103,104,3369,0⟩] :=
  one (R := 3369) j101_2156

theorem b101_102_104 : Done 2 34 [⟨102,103,3468,0⟩,⟨103,104,3369,0⟩] :=
  join b101_102_103 b101_103_104

theorem b101_101_104 : Done 2 34 [⟨101,102,3520,0⟩,⟨102,103,3468,0⟩,⟨103,104,3369,0⟩] :=
  join b101_101_102 b101_102_104

theorem b101_99_104 : Done 2 34 [⟨99,100,3681,0⟩,⟨100,101,3626,0⟩,⟨101,102,3520,0⟩,⟨102,103,3468,0⟩,⟨103,104,3369,0⟩] :=
  join b101_99_101 b101_101_104

theorem b101_95_104 : Done 2 34 [⟨95,96,4036,0⟩,⟨96,97,3974,0⟩,⟨97,98,3853,0⟩,⟨98,99,3794,0⟩,⟨99,100,3681,0⟩,⟨100,101,3626,0⟩,⟨101,102,3520,0⟩,⟨102,103,3468,0⟩,⟨103,104,3369,0⟩] :=
  join b101_95_99 b101_99_104

theorem b101_86_104 : Done 2 34 [⟨86,87,5085,0⟩,⟨87,88,4913,0⟩,⟨88,89,4830,0⟩,⟨89,90,4670,0⟩,⟨90,91,4592,0⟩,⟨91,92,4443,0⟩,⟨92,93,4372,0⟩,⟨93,94,4233,0⟩,⟨94,95,4166,0⟩,⟨95,96,4036,0⟩,⟨96,97,3974,0⟩,⟨97,98,3853,0⟩,⟨98,99,3794,0⟩,⟨99,100,3681,0⟩,⟨100,101,3626,0⟩,⟨101,102,3520,0⟩,⟨102,103,3468,0⟩,⟨103,104,3369,0⟩] :=
  join b101_86_95 b101_95_104

theorem b101_69_104 : Done 2 34 [⟨69,70,8240,0⟩,⟨70,71,8065,0⟩,⟨71,72,7731,0⟩,⟨72,73,7572,0⟩,⟨73,74,7267,0⟩,⟨74,75,7121,0⟩,⟨75,76,6842,0⟩,⟨76,77,6708,0⟩,⟨77,78,6452,0⟩,⟨78,79,6329,0⟩,⟨79,80,6093,0⟩,⟨80,81,5980,0⟩,⟨81,82,5762,0⟩,⟨82,83,5658,0⟩,⟨83,84,5457,0⟩,⟨84,85,5360,0⟩,⟨85,86,5175,0⟩,⟨86,87,5085,0⟩,⟨87,88,4913,0⟩,⟨88,89,4830,0⟩,⟨89,90,4670,0⟩,⟨90,91,4592,0⟩,⟨91,92,4443,0⟩,⟨92,93,4372,0⟩,⟨93,94,4233,0⟩,⟨94,95,4166,0⟩,⟨95,96,4036,0⟩,⟨96,97,3974,0⟩,⟨97,98,3853,0⟩,⟨98,99,3794,0⟩,⟨99,100,3681,0⟩,⟨100,101,3626,0⟩,⟨101,102,3520,0⟩,⟨102,103,3468,0⟩,⟨103,104,3369,0⟩] :=
  join b101_69_86 b101_86_104

theorem j101_2164 : Rect 2 34 104 105 1 1661 :=
  horiz r101_2044 r101_2045

theorem j101_2165 : Rect 2 34 104 105 1661 3322 :=
  horiz r101_2046 r101_2047

theorem j101_2166 : Rect 2 34 104 105 1 3322 :=
  horiz j101_2164 j101_2165

theorem b101_104_105 : Done 2 34 [⟨104,105,3321,0⟩] :=
  one (R := 3321) j101_2166

theorem j101_2168 : Rect 2 34 105 106 1 1614 :=
  horiz r101_2048 r101_2049

theorem j101_2169 : Rect 2 34 105 106 1614 3228 :=
  horiz r101_2050 r101_2051

theorem j101_2170 : Rect 2 34 105 106 1 3228 :=
  horiz j101_2168 j101_2169

theorem b101_105_106 : Done 2 34 [⟨105,106,3227,0⟩] :=
  one (R := 3227) j101_2170

theorem b101_104_106 : Done 2 34 [⟨104,105,3321,0⟩,⟨105,106,3227,0⟩] :=
  join b101_104_105 b101_105_106

theorem j101_2173 : Rect 2 34 106 107 1 1592 :=
  horiz r101_2052 r101_2053

theorem j101_2174 : Rect 2 34 106 107 1592 3183 :=
  horiz r101_2054 r101_2055

theorem j101_2175 : Rect 2 34 106 107 1 3183 :=
  horiz j101_2173 j101_2174

theorem b101_106_107 : Done 2 34 [⟨106,107,3182,0⟩] :=
  one (R := 3182) j101_2175

theorem j101_2177 : Rect 2 34 107 108 1 1548 :=
  horiz r101_2056 r101_2057

theorem j101_2178 : Rect 2 34 107 108 1548 3095 :=
  horiz r101_2058 r101_2059

theorem j101_2179 : Rect 2 34 107 108 1 3095 :=
  horiz j101_2177 j101_2178

theorem b101_107_108 : Done 2 34 [⟨107,108,3094,0⟩] :=
  one (R := 3094) j101_2179

theorem b101_106_108 : Done 2 34 [⟨106,107,3182,0⟩,⟨107,108,3094,0⟩] :=
  join b101_106_107 b101_107_108

theorem b101_104_108 : Done 2 34 [⟨104,105,3321,0⟩,⟨105,106,3227,0⟩,⟨106,107,3182,0⟩,⟨107,108,3094,0⟩] :=
  join b101_104_106 b101_106_108

theorem j101_2183 : Rect 2 34 108 109 1 3052 :=
  horiz r101_2060 r101_2061

theorem b101_108_109 : Done 2 34 [⟨108,109,3051,0⟩] :=
  one (R := 3051) j101_2183

theorem j101_2185 : Rect 2 34 109 110 1 2969 :=
  horiz r101_2062 r101_2063

theorem b101_109_110 : Done 2 34 [⟨109,110,2968,0⟩] :=
  one (R := 2968) j101_2185

theorem b101_108_110 : Done 2 34 [⟨108,109,3051,0⟩,⟨109,110,2968,0⟩] :=
  join b101_108_109 b101_109_110

theorem j101_2188 : Rect 2 34 110 111 1 2929 :=
  horiz r101_2064 r101_2065

theorem b101_110_111 : Done 2 34 [⟨110,111,2928,0⟩] :=
  one (R := 2928) j101_2188

theorem j101_2190 : Rect 2 34 111 112 1 2851 :=
  horiz r101_2066 r101_2067

theorem b101_111_112 : Done 2 34 [⟨111,112,2850,0⟩] :=
  one (R := 2850) j101_2190

theorem b101_110_112 : Done 2 34 [⟨110,111,2928,0⟩,⟨111,112,2850,0⟩] :=
  join b101_110_111 b101_111_112

theorem b101_108_112 : Done 2 34 [⟨108,109,3051,0⟩,⟨109,110,2968,0⟩,⟨110,111,2928,0⟩,⟨111,112,2850,0⟩] :=
  join b101_108_110 b101_110_112

theorem b101_104_112 : Done 2 34 [⟨104,105,3321,0⟩,⟨105,106,3227,0⟩,⟨106,107,3182,0⟩,⟨107,108,3094,0⟩,⟨108,109,3051,0⟩,⟨109,110,2968,0⟩,⟨110,111,2928,0⟩,⟨111,112,2850,0⟩] :=
  join b101_104_108 b101_108_112

theorem j101_2195 : Rect 2 34 112 113 1 2813 :=
  horiz r101_2068 r101_2069

theorem b101_112_113 : Done 2 34 [⟨112,113,2812,0⟩] :=
  one (R := 2812) j101_2195

theorem j101_2197 : Rect 2 34 113 114 1 2739 :=
  horiz r101_2070 r101_2071

theorem b101_113_114 : Done 2 34 [⟨113,114,2738,0⟩] :=
  one (R := 2738) j101_2197

theorem b101_112_114 : Done 2 34 [⟨112,113,2812,0⟩,⟨113,114,2738,0⟩] :=
  join b101_112_113 b101_113_114

theorem j101_2200 : Rect 2 34 114 115 1 2704 :=
  horiz r101_2072 r101_2073

theorem b101_114_115 : Done 2 34 [⟨114,115,2703,0⟩] :=
  one (R := 2703) j101_2200

theorem j101_2202 : Rect 2 34 115 116 1 2634 :=
  horiz r101_2074 r101_2075

theorem b101_115_116 : Done 2 34 [⟨115,116,2633,0⟩] :=
  one (R := 2633) j101_2202

theorem b101_114_116 : Done 2 34 [⟨114,115,2703,0⟩,⟨115,116,2633,0⟩] :=
  join b101_114_115 b101_115_116

theorem b101_112_116 : Done 2 34 [⟨112,113,2812,0⟩,⟨113,114,2738,0⟩,⟨114,115,2703,0⟩,⟨115,116,2633,0⟩] :=
  join b101_112_114 b101_114_116

theorem j101_2206 : Rect 2 34 116 117 1 2600 :=
  horiz r101_2076 r101_2077

theorem b101_116_117 : Done 2 34 [⟨116,117,2599,0⟩] :=
  one (R := 2599) j101_2206

theorem j101_2208 : Rect 2 34 117 118 1 2534 :=
  horiz r101_2078 r101_2079

theorem b101_117_118 : Done 2 34 [⟨117,118,2533,0⟩] :=
  one (R := 2533) j101_2208

theorem b101_116_118 : Done 2 34 [⟨116,117,2599,0⟩,⟨117,118,2533,0⟩] :=
  join b101_116_117 b101_117_118

theorem j101_2211 : Rect 2 34 118 119 1 2502 :=
  horiz r101_2080 r101_2081

theorem b101_118_119 : Done 2 34 [⟨118,119,2501,0⟩] :=
  one (R := 2501) j101_2211

theorem j101_2213 : Rect 2 34 119 120 1 2440 :=
  horiz r101_2082 r101_2083

theorem b101_119_120 : Done 2 34 [⟨119,120,2439,0⟩] :=
  one (R := 2439) j101_2213

theorem j101_2215 : Rect 2 34 120 121 1 2410 :=
  horiz r101_2084 r101_2085

theorem b101_120_121 : Done 2 34 [⟨120,121,2409,0⟩] :=
  one (R := 2409) j101_2215

theorem b101_119_121 : Done 2 34 [⟨119,120,2439,0⟩,⟨120,121,2409,0⟩] :=
  join b101_119_120 b101_120_121

theorem b101_118_121 : Done 2 34 [⟨118,119,2501,0⟩,⟨119,120,2439,0⟩,⟨120,121,2409,0⟩] :=
  join b101_118_119 b101_119_121

theorem b101_116_121 : Done 2 34 [⟨116,117,2599,0⟩,⟨117,118,2533,0⟩,⟨118,119,2501,0⟩,⟨119,120,2439,0⟩,⟨120,121,2409,0⟩] :=
  join b101_116_118 b101_118_121

theorem b101_112_121 : Done 2 34 [⟨112,113,2812,0⟩,⟨113,114,2738,0⟩,⟨114,115,2703,0⟩,⟨115,116,2633,0⟩,⟨116,117,2599,0⟩,⟨117,118,2533,0⟩,⟨118,119,2501,0⟩,⟨119,120,2439,0⟩,⟨120,121,2409,0⟩] :=
  join b101_112_116 b101_116_121

theorem b101_104_121 : Done 2 34 [⟨104,105,3321,0⟩,⟨105,106,3227,0⟩,⟨106,107,3182,0⟩,⟨107,108,3094,0⟩,⟨108,109,3051,0⟩,⟨109,110,2968,0⟩,⟨110,111,2928,0⟩,⟨111,112,2850,0⟩,⟨112,113,2812,0⟩,⟨113,114,2738,0⟩,⟨114,115,2703,0⟩,⟨115,116,2633,0⟩,⟨116,117,2599,0⟩,⟨117,118,2533,0⟩,⟨118,119,2501,0⟩,⟨119,120,2439,0⟩,⟨120,121,2409,0⟩] :=
  join b101_104_112 b101_112_121

theorem j101_2222 : Rect 2 34 121 122 1 2351 :=
  horiz r101_2086 r101_2087

theorem b101_121_122 : Done 2 34 [⟨121,122,2350,0⟩] :=
  one (R := 2350) j101_2222

theorem j101_2224 : Rect 2 34 122 123 1 2322 :=
  horiz r101_2088 r101_2089

theorem b101_122_123 : Done 2 34 [⟨122,123,2321,0⟩] :=
  one (R := 2321) j101_2224

theorem b101_121_123 : Done 2 34 [⟨121,122,2350,0⟩,⟨122,123,2321,0⟩] :=
  join b101_121_122 b101_122_123

theorem j101_2227 : Rect 2 34 123 124 1 2266 :=
  horiz r101_2090 r101_2091

theorem b101_123_124 : Done 2 34 [⟨123,124,2265,0⟩] :=
  one (R := 2265) j101_2227

theorem j101_2229 : Rect 2 34 124 125 1 2239 :=
  horiz r101_2092 r101_2093

theorem b101_124_125 : Done 2 34 [⟨124,125,2238,0⟩] :=
  one (R := 2238) j101_2229

theorem b101_123_125 : Done 2 34 [⟨123,124,2265,0⟩,⟨124,125,2238,0⟩] :=
  join b101_123_124 b101_124_125

theorem b101_121_125 : Done 2 34 [⟨121,122,2350,0⟩,⟨122,123,2321,0⟩,⟨123,124,2265,0⟩,⟨124,125,2238,0⟩] :=
  join b101_121_123 b101_123_125

theorem j101_2233 : Rect 2 34 125 126 1 2186 :=
  horiz r101_2094 r101_2095

theorem b101_125_126 : Done 2 34 [⟨125,126,2185,0⟩] :=
  one (R := 2185) j101_2233

theorem j101_2235 : Rect 2 34 126 127 1 2160 :=
  horiz r101_2096 r101_2097

theorem b101_126_127 : Done 2 34 [⟨126,127,2159,0⟩] :=
  one (R := 2159) j101_2235

theorem b101_125_127 : Done 2 34 [⟨125,126,2185,0⟩,⟨126,127,2159,0⟩] :=
  join b101_125_126 b101_126_127

theorem j101_2238 : Rect 2 34 127 128 1 2109 :=
  horiz r101_2098 r101_2099

theorem b101_127_128 : Done 2 34 [⟨127,128,2108,0⟩] :=
  one (R := 2108) j101_2238

theorem j101_2240 : Rect 2 34 128 129 1 2085 :=
  horiz r101_2100 r101_2101

theorem b101_128_129 : Done 2 34 [⟨128,129,2084,0⟩] :=
  one (R := 2084) j101_2240

theorem j101_2242 : Rect 2 34 129 130 1 2037 :=
  horiz r101_2102 r101_2103

theorem b101_129_130 : Done 2 34 [⟨129,130,2036,0⟩] :=
  one (R := 2036) j101_2242

theorem b101_128_130 : Done 2 34 [⟨128,129,2084,0⟩,⟨129,130,2036,0⟩] :=
  join b101_128_129 b101_129_130

theorem b101_127_130 : Done 2 34 [⟨127,128,2108,0⟩,⟨128,129,2084,0⟩,⟨129,130,2036,0⟩] :=
  join b101_127_128 b101_128_130

theorem b101_125_130 : Done 2 34 [⟨125,126,2185,0⟩,⟨126,127,2159,0⟩,⟨127,128,2108,0⟩,⟨128,129,2084,0⟩,⟨129,130,2036,0⟩] :=
  join b101_125_127 b101_127_130

theorem b101_121_130 : Done 2 34 [⟨121,122,2350,0⟩,⟨122,123,2321,0⟩,⟨123,124,2265,0⟩,⟨124,125,2238,0⟩,⟨125,126,2185,0⟩,⟨126,127,2159,0⟩,⟨127,128,2108,0⟩,⟨128,129,2084,0⟩,⟨129,130,2036,0⟩] :=
  join b101_121_125 b101_125_130

theorem j101_2248 : Rect 2 34 130 131 1 2014 :=
  horiz r101_2104 r101_2105

theorem b101_130_131 : Done 2 34 [⟨130,131,2013,0⟩] :=
  one (R := 2013) j101_2248

theorem j101_2250 : Rect 2 34 131 132 1 1968 :=
  horiz r101_2106 r101_2107

theorem b101_131_132 : Done 2 34 [⟨131,132,1967,0⟩] :=
  one (R := 1967) j101_2250

theorem b101_130_132 : Done 2 34 [⟨130,131,2013,0⟩,⟨131,132,1967,0⟩] :=
  join b101_130_131 b101_131_132

theorem j101_2253 : Rect 2 34 132 133 1 1946 :=
  horiz r101_2108 r101_2109

theorem b101_132_133 : Done 2 34 [⟨132,133,1945,0⟩] :=
  one (R := 1945) j101_2253

theorem j101_2255 : Rect 2 34 133 134 1 1902 :=
  horiz r101_2110 r101_2111

theorem b101_133_134 : Done 2 34 [⟨133,134,1901,0⟩] :=
  one (R := 1901) j101_2255

theorem b101_132_134 : Done 2 34 [⟨132,133,1945,0⟩,⟨133,134,1901,0⟩] :=
  join b101_132_133 b101_133_134

theorem b101_130_134 : Done 2 34 [⟨130,131,2013,0⟩,⟨131,132,1967,0⟩,⟨132,133,1945,0⟩,⟨133,134,1901,0⟩] :=
  join b101_130_132 b101_132_134

theorem j101_2259 : Rect 2 34 134 135 1 1881 :=
  horiz r101_2112 r101_2113

theorem b101_134_135 : Done 2 34 [⟨134,135,1880,0⟩] :=
  one (R := 1880) j101_2259

theorem j101_2261 : Rect 2 34 135 136 1 1840 :=
  horiz r101_2114 r101_2115

theorem b101_135_136 : Done 2 34 [⟨135,136,1839,0⟩] :=
  one (R := 1839) j101_2261

theorem b101_134_136 : Done 2 34 [⟨134,135,1880,0⟩,⟨135,136,1839,0⟩] :=
  join b101_134_135 b101_135_136

theorem j101_2264 : Rect 2 34 136 137 1 1820 :=
  horiz r101_2116 r101_2117

theorem b101_136_137 : Done 2 34 [⟨136,137,1819,0⟩] :=
  one (R := 1819) j101_2264

theorem j101_2266 : Rect 2 34 137 138 1 1780 :=
  horiz r101_2118 r101_2119

theorem b101_137_138 : Done 2 34 [⟨137,138,1779,0⟩] :=
  one (R := 1779) j101_2266

theorem j101_2268 : Rect 2 34 138 139 1 1761 :=
  horiz r101_2120 r101_2121

theorem b101_138_139 : Done 2 34 [⟨138,139,1760,0⟩] :=
  one (R := 1760) j101_2268

theorem b101_137_139 : Done 2 34 [⟨137,138,1779,0⟩,⟨138,139,1760,0⟩] :=
  join b101_137_138 b101_138_139

theorem b101_136_139 : Done 2 34 [⟨136,137,1819,0⟩,⟨137,138,1779,0⟩,⟨138,139,1760,0⟩] :=
  join b101_136_137 b101_137_139

theorem b101_134_139 : Done 2 34 [⟨134,135,1880,0⟩,⟨135,136,1839,0⟩,⟨136,137,1819,0⟩,⟨137,138,1779,0⟩,⟨138,139,1760,0⟩] :=
  join b101_134_136 b101_136_139

theorem b101_130_139 : Done 2 34 [⟨130,131,2013,0⟩,⟨131,132,1967,0⟩,⟨132,133,1945,0⟩,⟨133,134,1901,0⟩,⟨134,135,1880,0⟩,⟨135,136,1839,0⟩,⟨136,137,1819,0⟩,⟨137,138,1779,0⟩,⟨138,139,1760,0⟩] :=
  join b101_130_134 b101_134_139

theorem b101_121_139 : Done 2 34 [⟨121,122,2350,0⟩,⟨122,123,2321,0⟩,⟨123,124,2265,0⟩,⟨124,125,2238,0⟩,⟨125,126,2185,0⟩,⟨126,127,2159,0⟩,⟨127,128,2108,0⟩,⟨128,129,2084,0⟩,⟨129,130,2036,0⟩,⟨130,131,2013,0⟩,⟨131,132,1967,0⟩,⟨132,133,1945,0⟩,⟨133,134,1901,0⟩,⟨134,135,1880,0⟩,⟨135,136,1839,0⟩,⟨136,137,1819,0⟩,⟨137,138,1779,0⟩,⟨138,139,1760,0⟩] :=
  join b101_121_130 b101_130_139

theorem b101_104_139 : Done 2 34 [⟨104,105,3321,0⟩,⟨105,106,3227,0⟩,⟨106,107,3182,0⟩,⟨107,108,3094,0⟩,⟨108,109,3051,0⟩,⟨109,110,2968,0⟩,⟨110,111,2928,0⟩,⟨111,112,2850,0⟩,⟨112,113,2812,0⟩,⟨113,114,2738,0⟩,⟨114,115,2703,0⟩,⟨115,116,2633,0⟩,⟨116,117,2599,0⟩,⟨117,118,2533,0⟩,⟨118,119,2501,0⟩,⟨119,120,2439,0⟩,⟨120,121,2409,0⟩,⟨121,122,2350,0⟩,⟨122,123,2321,0⟩,⟨123,124,2265,0⟩,⟨124,125,2238,0⟩,⟨125,126,2185,0⟩,⟨126,127,2159,0⟩,⟨127,128,2108,0⟩,⟨128,129,2084,0⟩,⟨129,130,2036,0⟩,⟨130,131,2013,0⟩,⟨131,132,1967,0⟩,⟨132,133,1945,0⟩,⟨133,134,1901,0⟩,⟨134,135,1880,0⟩,⟨135,136,1839,0⟩,⟨136,137,1819,0⟩,⟨137,138,1779,0⟩,⟨138,139,1760,0⟩] :=
  join b101_104_121 b101_121_139

theorem b101_69_139 : Done 2 34 [⟨69,70,8240,0⟩,⟨70,71,8065,0⟩,⟨71,72,7731,0⟩,⟨72,73,7572,0⟩,⟨73,74,7267,0⟩,⟨74,75,7121,0⟩,⟨75,76,6842,0⟩,⟨76,77,6708,0⟩,⟨77,78,6452,0⟩,⟨78,79,6329,0⟩,⟨79,80,6093,0⟩,⟨80,81,5980,0⟩,⟨81,82,5762,0⟩,⟨82,83,5658,0⟩,⟨83,84,5457,0⟩,⟨84,85,5360,0⟩,⟨85,86,5175,0⟩,⟨86,87,5085,0⟩,⟨87,88,4913,0⟩,⟨88,89,4830,0⟩,⟨89,90,4670,0⟩,⟨90,91,4592,0⟩,⟨91,92,4443,0⟩,⟨92,93,4372,0⟩,⟨93,94,4233,0⟩,⟨94,95,4166,0⟩,⟨95,96,4036,0⟩,⟨96,97,3974,0⟩,⟨97,98,3853,0⟩,⟨98,99,3794,0⟩,⟨99,100,3681,0⟩,⟨100,101,3626,0⟩,⟨101,102,3520,0⟩,⟨102,103,3468,0⟩,⟨103,104,3369,0⟩,⟨104,105,3321,0⟩,⟨105,106,3227,0⟩,⟨106,107,3182,0⟩,⟨107,108,3094,0⟩,⟨108,109,3051,0⟩,⟨109,110,2968,0⟩,⟨110,111,2928,0⟩,⟨111,112,2850,0⟩,⟨112,113,2812,0⟩,⟨113,114,2738,0⟩,⟨114,115,2703,0⟩,⟨115,116,2633,0⟩,⟨116,117,2599,0⟩,⟨117,118,2533,0⟩,⟨118,119,2501,0⟩,⟨119,120,2439,0⟩,⟨120,121,2409,0⟩,⟨121,122,2350,0⟩,⟨122,123,2321,0⟩,⟨123,124,2265,0⟩,⟨124,125,2238,0⟩,⟨125,126,2185,0⟩,⟨126,127,2159,0⟩,⟨127,128,2108,0⟩,⟨128,129,2084,0⟩,⟨129,130,2036,0⟩,⟨130,131,2013,0⟩,⟨131,132,1967,0⟩,⟨132,133,1945,0⟩,⟨133,134,1901,0⟩,⟨134,135,1880,0⟩,⟨135,136,1839,0⟩,⟨136,137,1819,0⟩,⟨137,138,1779,0⟩,⟨138,139,1760,0⟩] :=
  join b101_69_104 b101_104_139

theorem b101_0_139 : Done 2 34 [⟨0,1,1368549052,1553043⟩,⟨1,2,36608156,694542⟩,⟨2,3,17170770,586995⟩,⟨3,4,6210503,468260⟩,⟨4,5,4264693,430736⟩,⟨5,6,2332116,376668⟩,⟨6,7,1815786,356292⟩,⟨7,8,1181334,323831⟩,⟨8,9,979253,310608⟩,⟨9,10,701237,288392⟩,⟨10,11,603526,278934⟩,⟨11,12,459311,262512⟩,⟨12,13,405327,255318⟩,⟨13,14,321733,242544⟩,⟨14,15,289038,236836⟩,⟨15,16,236613,226534⟩,⟨16,17,215436,221863⟩,⟨17,18,180567,213326⟩,⟨18,19,166128,0⟩,⟨19,20,141854,0⟩,⟨20,21,131603,0⟩,⟨21,22,114078,0⟩,⟨22,23,106559,0⟩,⟨23,24,93525,0⟩,⟨24,25,87858,0⟩,⟨25,26,77921,0⟩,⟨26,27,73552,0⟩,⟨27,28,65816,0⟩,⟨28,29,62383,0⟩,⟨29,30,56251,0⟩,⟨30,31,53507,0⟩,⟨31,32,48571,0⟩,⟨32,33,46347,0⟩,⟨33,34,42319,0⟩,⟨34,35,40492,0⟩,⟨35,36,37166,0⟩,⟨36,37,35649,0⟩,⟨37,38,32872,0⟩,⟨38,39,31600,0⟩,⟨39,40,29260,0⟩,⟨40,41,28183,0⟩,⟨41,42,26194,0⟩,⟨42,43,25275,0⟩,⟨43,44,23572,0⟩,⟨44,45,22782,0⟩,⟨45,46,21312,0⟩,⟨46,47,20628,0⟩,⟨47,48,19353,0⟩,⟨48,49,18757,0⟩,⟨49,50,17643,0⟩,⟨50,51,17122,0⟩,⟨51,52,16144,0⟩,⟨52,53,15685,0⟩,⟨53,54,14821,0⟩,⟨54,55,14415,0⟩,⟨55,56,13650,0⟩,⟨56,57,13289,0⟩,⟨57,58,12608,0⟩,⟨58,59,12286,0⟩,⟨59,60,11677,0⟩,⟨60,61,11388,0⟩,⟨61,62,10842,0⟩,⟨62,63,10583,0⟩,⟨63,64,10091,0⟩,⟨64,65,9857,0⟩,⟨65,66,9412,0⟩,⟨66,67,9201,0⟩,⟨67,68,8798,0⟩,⟨68,69,8606,0⟩,⟨69,70,8240,0⟩,⟨70,71,8065,0⟩,⟨71,72,7731,0⟩,⟨72,73,7572,0⟩,⟨73,74,7267,0⟩,⟨74,75,7121,0⟩,⟨75,76,6842,0⟩,⟨76,77,6708,0⟩,⟨77,78,6452,0⟩,⟨78,79,6329,0⟩,⟨79,80,6093,0⟩,⟨80,81,5980,0⟩,⟨81,82,5762,0⟩,⟨82,83,5658,0⟩,⟨83,84,5457,0⟩,⟨84,85,5360,0⟩,⟨85,86,5175,0⟩,⟨86,87,5085,0⟩,⟨87,88,4913,0⟩,⟨88,89,4830,0⟩,⟨89,90,4670,0⟩,⟨90,91,4592,0⟩,⟨91,92,4443,0⟩,⟨92,93,4372,0⟩,⟨93,94,4233,0⟩,⟨94,95,4166,0⟩,⟨95,96,4036,0⟩,⟨96,97,3974,0⟩,⟨97,98,3853,0⟩,⟨98,99,3794,0⟩,⟨99,100,3681,0⟩,⟨100,101,3626,0⟩,⟨101,102,3520,0⟩,⟨102,103,3468,0⟩,⟨103,104,3369,0⟩,⟨104,105,3321,0⟩,⟨105,106,3227,0⟩,⟨106,107,3182,0⟩,⟨107,108,3094,0⟩,⟨108,109,3051,0⟩,⟨109,110,2968,0⟩,⟨110,111,2928,0⟩,⟨111,112,2850,0⟩,⟨112,113,2812,0⟩,⟨113,114,2738,0⟩,⟨114,115,2703,0⟩,⟨115,116,2633,0⟩,⟨116,117,2599,0⟩,⟨117,118,2533,0⟩,⟨118,119,2501,0⟩,⟨119,120,2439,0⟩,⟨120,121,2409,0⟩,⟨121,122,2350,0⟩,⟨122,123,2321,0⟩,⟨123,124,2265,0⟩,⟨124,125,2238,0⟩,⟨125,126,2185,0⟩,⟨126,127,2159,0⟩,⟨127,128,2108,0⟩,⟨128,129,2084,0⟩,⟨129,130,2036,0⟩,⟨130,131,2013,0⟩,⟨131,132,1967,0⟩,⟨132,133,1945,0⟩,⟨133,134,1901,0⟩,⟨134,135,1880,0⟩,⟨135,136,1839,0⟩,⟨136,137,1819,0⟩,⟨137,138,1779,0⟩,⟨138,139,1760,0⟩] :=
  join b101_0_69 b101_69_139

theorem j101_2278 : Rect 2 34 139 140 1 1723 :=
  horiz r101_2122 r101_2123

theorem b101_139_140 : Done 2 34 [⟨139,140,1722,0⟩] :=
  one (R := 1722) j101_2278

theorem j101_2280 : Rect 2 34 140 141 1 1705 :=
  horiz r101_2124 r101_2125

theorem b101_140_141 : Done 2 34 [⟨140,141,1704,0⟩] :=
  one (R := 1704) j101_2280

theorem b101_139_141 : Done 2 34 [⟨139,140,1722,0⟩,⟨140,141,1704,0⟩] :=
  join b101_139_140 b101_140_141

theorem j101_2283 : Rect 2 34 141 142 1 1669 :=
  horiz r101_2126 r101_2127

theorem b101_141_142 : Done 2 34 [⟨141,142,1668,0⟩] :=
  one (R := 1668) j101_2283

theorem j101_2285 : Rect 2 34 142 143 1 1652 :=
  horiz r101_2128 r101_2129

theorem b101_142_143 : Done 2 34 [⟨142,143,1651,0⟩] :=
  one (R := 1651) j101_2285

theorem b101_141_143 : Done 2 34 [⟨141,142,1668,0⟩,⟨142,143,1651,0⟩] :=
  join b101_141_142 b101_142_143

theorem b101_139_143 : Done 2 34 [⟨139,140,1722,0⟩,⟨140,141,1704,0⟩,⟨141,142,1668,0⟩,⟨142,143,1651,0⟩] :=
  join b101_139_141 b101_141_143

theorem j101_2289 : Rect 2 34 143 144 1 1617 :=
  horiz r101_2130 r101_2131

theorem b101_143_144 : Done 2 34 [⟨143,144,1616,0⟩] :=
  one (R := 1616) j101_2289

theorem j101_2291 : Rect 2 34 144 145 1 1601 :=
  horiz r101_2132 r101_2133

theorem b101_144_145 : Done 2 34 [⟨144,145,1600,0⟩] :=
  one (R := 1600) j101_2291

theorem b101_143_145 : Done 2 34 [⟨143,144,1616,0⟩,⟨144,145,1600,0⟩] :=
  join b101_143_144 b101_144_145

theorem j101_2294 : Rect 2 34 145 146 1 1568 :=
  horiz r101_2134 r101_2135

theorem b101_145_146 : Done 2 34 [⟨145,146,1567,0⟩] :=
  one (R := 1567) j101_2294

theorem j101_2296 : Rect 2 34 146 147 1 1552 :=
  horiz r101_2136 r101_2137

theorem b101_146_147 : Done 2 34 [⟨146,147,1551,0⟩] :=
  one (R := 1551) j101_2296

theorem b101_145_147 : Done 2 34 [⟨145,146,1567,0⟩,⟨146,147,1551,0⟩] :=
  join b101_145_146 b101_146_147

theorem b101_143_147 : Done 2 34 [⟨143,144,1616,0⟩,⟨144,145,1600,0⟩,⟨145,146,1567,0⟩,⟨146,147,1551,0⟩] :=
  join b101_143_145 b101_145_147

theorem b101_139_147 : Done 2 34 [⟨139,140,1722,0⟩,⟨140,141,1704,0⟩,⟨141,142,1668,0⟩,⟨142,143,1651,0⟩,⟨143,144,1616,0⟩,⟨144,145,1600,0⟩,⟨145,146,1567,0⟩,⟨146,147,1551,0⟩] :=
  join b101_139_143 b101_143_147

theorem b101_147_148 : Done 2 34 [⟨147,148,1520,0⟩] :=
  one (R := 1520) r101_2138

theorem b101_148_149 : Done 2 34 [⟨148,149,1504,0⟩] :=
  one (R := 1504) r101_2139

theorem b101_147_149 : Done 2 34 [⟨147,148,1520,0⟩,⟨148,149,1504,0⟩] :=
  join b101_147_148 b101_148_149

theorem b101_149_150 : Done 2 34 [⟨149,150,1474,0⟩] :=
  one (R := 1474) r101_2140

theorem b101_150_151 : Done 2 34 [⟨150,151,1460,0⟩] :=
  one (R := 1460) r101_2141

theorem b101_149_151 : Done 2 34 [⟨149,150,1474,0⟩,⟨150,151,1460,0⟩] :=
  join b101_149_150 b101_150_151

theorem b101_147_151 : Done 2 34 [⟨147,148,1520,0⟩,⟨148,149,1504,0⟩,⟨149,150,1474,0⟩,⟨150,151,1460,0⟩] :=
  join b101_147_149 b101_149_151

theorem b101_151_152 : Done 2 34 [⟨151,152,1431,0⟩] :=
  one (R := 1431) r101_2142

theorem b101_152_153 : Done 2 34 [⟨152,153,1417,0⟩] :=
  one (R := 1417) r101_2143

theorem b101_151_153 : Done 2 34 [⟨151,152,1431,0⟩,⟨152,153,1417,0⟩] :=
  join b101_151_152 b101_152_153

theorem b101_153_154 : Done 2 34 [⟨153,154,1389,0⟩] :=
  one (R := 1389) r101_2144

theorem b101_154_155 : Done 2 34 [⟨154,155,1376,0⟩] :=
  one (R := 1376) r101_2145

theorem b101_155_156 : Done 2 34 [⟨155,156,1349,0⟩] :=
  one (R := 1349) r101_2146

theorem b101_154_156 : Done 2 34 [⟨154,155,1376,0⟩,⟨155,156,1349,0⟩] :=
  join b101_154_155 b101_155_156

theorem b101_153_156 : Done 2 34 [⟨153,154,1389,0⟩,⟨154,155,1376,0⟩,⟨155,156,1349,0⟩] :=
  join b101_153_154 b101_154_156

theorem b101_151_156 : Done 2 34 [⟨151,152,1431,0⟩,⟨152,153,1417,0⟩,⟨153,154,1389,0⟩,⟨154,155,1376,0⟩,⟨155,156,1349,0⟩] :=
  join b101_151_153 b101_153_156

theorem b101_147_156 : Done 2 34 [⟨147,148,1520,0⟩,⟨148,149,1504,0⟩,⟨149,150,1474,0⟩,⟨150,151,1460,0⟩,⟨151,152,1431,0⟩,⟨152,153,1417,0⟩,⟨153,154,1389,0⟩,⟨154,155,1376,0⟩,⟨155,156,1349,0⟩] :=
  join b101_147_151 b101_151_156

theorem b101_139_156 : Done 2 34 [⟨139,140,1722,0⟩,⟨140,141,1704,0⟩,⟨141,142,1668,0⟩,⟨142,143,1651,0⟩,⟨143,144,1616,0⟩,⟨144,145,1600,0⟩,⟨145,146,1567,0⟩,⟨146,147,1551,0⟩,⟨147,148,1520,0⟩,⟨148,149,1504,0⟩,⟨149,150,1474,0⟩,⟨150,151,1460,0⟩,⟨151,152,1431,0⟩,⟨152,153,1417,0⟩,⟨153,154,1389,0⟩,⟨154,155,1376,0⟩,⟨155,156,1349,0⟩] :=
  join b101_139_147 b101_147_156

theorem b101_156_157 : Done 2 34 [⟨156,157,1336,0⟩] :=
  one (R := 1336) r101_2147

theorem b101_157_158 : Done 2 34 [⟨157,158,1311,0⟩] :=
  one (R := 1311) r101_2148

theorem b101_156_158 : Done 2 34 [⟨156,157,1336,0⟩,⟨157,158,1311,0⟩] :=
  join b101_156_157 b101_157_158

theorem b101_158_159 : Done 2 34 [⟨158,159,1299,0⟩] :=
  one (R := 1299) r101_2149

theorem b101_159_160 : Done 2 34 [⟨159,160,1274,0⟩] :=
  one (R := 1274) r101_2150

theorem b101_158_160 : Done 2 34 [⟨158,159,1299,0⟩,⟨159,160,1274,0⟩] :=
  join b101_158_159 b101_159_160

theorem b101_156_160 : Done 2 34 [⟨156,157,1336,0⟩,⟨157,158,1311,0⟩,⟨158,159,1299,0⟩,⟨159,160,1274,0⟩] :=
  join b101_156_158 b101_158_160

theorem b101_160_161 : Done 2 34 [⟨160,161,1263,0⟩] :=
  one (R := 1263) r101_2151

theorem b101_161_162 : Done 2 34 [⟨161,162,1239,0⟩] :=
  one (R := 1239) r101_2152

theorem b101_160_162 : Done 2 34 [⟨160,161,1263,0⟩,⟨161,162,1239,0⟩] :=
  join b101_160_161 b101_161_162

theorem b101_162_163 : Done 2 34 [⟨162,163,1228,0⟩] :=
  one (R := 1228) r101_2153

theorem b101_163_164 : Done 2 34 [⟨163,164,1205,0⟩] :=
  one (R := 1205) r101_2154

theorem b101_162_164 : Done 2 34 [⟨162,163,1228,0⟩,⟨163,164,1205,0⟩] :=
  join b101_162_163 b101_163_164

theorem b101_160_164 : Done 2 34 [⟨160,161,1263,0⟩,⟨161,162,1239,0⟩,⟨162,163,1228,0⟩,⟨163,164,1205,0⟩] :=
  join b101_160_162 b101_162_164

theorem b101_156_164 : Done 2 34 [⟨156,157,1336,0⟩,⟨157,158,1311,0⟩,⟨158,159,1299,0⟩,⟨159,160,1274,0⟩,⟨160,161,1263,0⟩,⟨161,162,1239,0⟩,⟨162,163,1228,0⟩,⟨163,164,1205,0⟩] :=
  join b101_156_160 b101_160_164

theorem b101_164_165 : Done 2 34 [⟨164,165,1194,0⟩] :=
  one (R := 1194) r101_2155

theorem b101_165_166 : Done 2 34 [⟨165,166,1173,0⟩] :=
  one (R := 1173) r101_2156

theorem b101_164_166 : Done 2 34 [⟨164,165,1194,0⟩,⟨165,166,1173,0⟩] :=
  join b101_164_165 b101_165_166

theorem b101_166_167 : Done 2 34 [⟨166,167,1162,0⟩] :=
  one (R := 1162) r101_2157

theorem b101_167_168 : Done 2 34 [⟨167,168,1142,0⟩] :=
  one (R := 1142) r101_2158

theorem b101_166_168 : Done 2 34 [⟨166,167,1162,0⟩,⟨167,168,1142,0⟩] :=
  join b101_166_167 b101_167_168

theorem b101_164_168 : Done 2 34 [⟨164,165,1194,0⟩,⟨165,166,1173,0⟩,⟨166,167,1162,0⟩,⟨167,168,1142,0⟩] :=
  join b101_164_166 b101_166_168

theorem b101_168_169 : Done 2 34 [⟨168,169,1132,0⟩] :=
  one (R := 1132) r101_2159

theorem b101_169_170 : Done 2 34 [⟨169,170,1112,0⟩] :=
  one (R := 1112) r101_2160

theorem b101_168_170 : Done 2 34 [⟨168,169,1132,0⟩,⟨169,170,1112,0⟩] :=
  join b101_168_169 b101_169_170

theorem b101_170_171 : Done 2 34 [⟨170,171,1102,0⟩] :=
  one (R := 1102) r101_2161

theorem b101_171_172 : Done 2 34 [⟨171,172,1083,0⟩] :=
  one (R := 1083) r101_2162

theorem b101_172_173 : Done 2 34 [⟨172,173,1073,0⟩] :=
  one (R := 1073) r101_2163

theorem b101_171_173 : Done 2 34 [⟨171,172,1083,0⟩,⟨172,173,1073,0⟩] :=
  join b101_171_172 b101_172_173

theorem b101_170_173 : Done 2 34 [⟨170,171,1102,0⟩,⟨171,172,1083,0⟩,⟨172,173,1073,0⟩] :=
  join b101_170_171 b101_171_173

theorem b101_168_173 : Done 2 34 [⟨168,169,1132,0⟩,⟨169,170,1112,0⟩,⟨170,171,1102,0⟩,⟨171,172,1083,0⟩,⟨172,173,1073,0⟩] :=
  join b101_168_170 b101_170_173

theorem b101_164_173 : Done 2 34 [⟨164,165,1194,0⟩,⟨165,166,1173,0⟩,⟨166,167,1162,0⟩,⟨167,168,1142,0⟩,⟨168,169,1132,0⟩,⟨169,170,1112,0⟩,⟨170,171,1102,0⟩,⟨171,172,1083,0⟩,⟨172,173,1073,0⟩] :=
  join b101_164_168 b101_168_173

theorem b101_156_173 : Done 2 34 [⟨156,157,1336,0⟩,⟨157,158,1311,0⟩,⟨158,159,1299,0⟩,⟨159,160,1274,0⟩,⟨160,161,1263,0⟩,⟨161,162,1239,0⟩,⟨162,163,1228,0⟩,⟨163,164,1205,0⟩,⟨164,165,1194,0⟩,⟨165,166,1173,0⟩,⟨166,167,1162,0⟩,⟨167,168,1142,0⟩,⟨168,169,1132,0⟩,⟨169,170,1112,0⟩,⟨170,171,1102,0⟩,⟨171,172,1083,0⟩,⟨172,173,1073,0⟩] :=
  join b101_156_164 b101_164_173

theorem b101_139_173 : Done 2 34 [⟨139,140,1722,0⟩,⟨140,141,1704,0⟩,⟨141,142,1668,0⟩,⟨142,143,1651,0⟩,⟨143,144,1616,0⟩,⟨144,145,1600,0⟩,⟨145,146,1567,0⟩,⟨146,147,1551,0⟩,⟨147,148,1520,0⟩,⟨148,149,1504,0⟩,⟨149,150,1474,0⟩,⟨150,151,1460,0⟩,⟨151,152,1431,0⟩,⟨152,153,1417,0⟩,⟨153,154,1389,0⟩,⟨154,155,1376,0⟩,⟨155,156,1349,0⟩,⟨156,157,1336,0⟩,⟨157,158,1311,0⟩,⟨158,159,1299,0⟩,⟨159,160,1274,0⟩,⟨160,161,1263,0⟩,⟨161,162,1239,0⟩,⟨162,163,1228,0⟩,⟨163,164,1205,0⟩,⟨164,165,1194,0⟩,⟨165,166,1173,0⟩,⟨166,167,1162,0⟩,⟨167,168,1142,0⟩,⟨168,169,1132,0⟩,⟨169,170,1112,0⟩,⟨170,171,1102,0⟩,⟨171,172,1083,0⟩,⟨172,173,1073,0⟩] :=
  join b101_139_156 b101_156_173

theorem b101_173_174 : Done 2 34 [⟨173,174,1055,0⟩] :=
  one (R := 1055) r101_2164

theorem b101_174_175 : Done 2 34 [⟨174,175,1046,0⟩] :=
  one (R := 1046) r101_2165

theorem b101_173_175 : Done 2 34 [⟨173,174,1055,0⟩,⟨174,175,1046,0⟩] :=
  join b101_173_174 b101_174_175

theorem b101_175_176 : Done 2 34 [⟨175,176,1028,0⟩] :=
  one (R := 1028) r101_2166

theorem b101_176_177 : Done 2 34 [⟨176,177,1019,0⟩] :=
  one (R := 1019) r101_2167

theorem b101_175_177 : Done 2 34 [⟨175,176,1028,0⟩,⟨176,177,1019,0⟩] :=
  join b101_175_176 b101_176_177

theorem b101_173_177 : Done 2 34 [⟨173,174,1055,0⟩,⟨174,175,1046,0⟩,⟨175,176,1028,0⟩,⟨176,177,1019,0⟩] :=
  join b101_173_175 b101_175_177

theorem b101_177_178 : Done 2 34 [⟨177,178,1002,0⟩] :=
  one (R := 1002) r101_2168

theorem b101_178_179 : Done 2 34 [⟨178,179,994,0⟩] :=
  one (R := 994) r101_2169

theorem b101_177_179 : Done 2 34 [⟨177,178,1002,0⟩,⟨178,179,994,0⟩] :=
  join b101_177_178 b101_178_179

theorem b101_179_180 : Done 2 34 [⟨179,180,977,0⟩] :=
  one (R := 977) r101_2170

theorem b101_180_181 : Done 2 34 [⟨180,181,969,0⟩] :=
  one (R := 969) r101_2171

theorem b101_179_181 : Done 2 34 [⟨179,180,977,0⟩,⟨180,181,969,0⟩] :=
  join b101_179_180 b101_180_181

theorem b101_177_181 : Done 2 34 [⟨177,178,1002,0⟩,⟨178,179,994,0⟩,⟨179,180,977,0⟩,⟨180,181,969,0⟩] :=
  join b101_177_179 b101_179_181

theorem b101_173_181 : Done 2 34 [⟨173,174,1055,0⟩,⟨174,175,1046,0⟩,⟨175,176,1028,0⟩,⟨176,177,1019,0⟩,⟨177,178,1002,0⟩,⟨178,179,994,0⟩,⟨179,180,977,0⟩,⟨180,181,969,0⟩] :=
  join b101_173_177 b101_177_181

theorem b101_181_182 : Done 2 34 [⟨181,182,953,0⟩] :=
  one (R := 953) r101_2172

theorem b101_182_183 : Done 2 34 [⟨182,183,945,0⟩] :=
  one (R := 945) r101_2173

theorem b101_181_183 : Done 2 34 [⟨181,182,953,0⟩,⟨182,183,945,0⟩] :=
  join b101_181_182 b101_182_183

theorem b101_183_184 : Done 2 34 [⟨183,184,930,0⟩] :=
  one (R := 930) r101_2174

theorem b101_184_185 : Done 2 34 [⟨184,185,922,0⟩] :=
  one (R := 922) r101_2175

theorem b101_183_185 : Done 2 34 [⟨183,184,930,0⟩,⟨184,185,922,0⟩] :=
  join b101_183_184 b101_184_185

theorem b101_181_185 : Done 2 34 [⟨181,182,953,0⟩,⟨182,183,945,0⟩,⟨183,184,930,0⟩,⟨184,185,922,0⟩] :=
  join b101_181_183 b101_183_185

theorem b101_185_186 : Done 2 34 [⟨185,186,908,0⟩] :=
  one (R := 908) r101_2176

theorem b101_186_187 : Done 2 34 [⟨186,187,900,0⟩] :=
  one (R := 900) r101_2177

theorem b101_185_187 : Done 2 34 [⟨185,186,908,0⟩,⟨186,187,900,0⟩] :=
  join b101_185_186 b101_186_187

theorem b101_187_188 : Done 2 34 [⟨187,188,886,0⟩] :=
  one (R := 886) r101_2178

theorem b101_188_189 : Done 2 34 [⟨188,189,879,0⟩] :=
  one (R := 879) r101_2179

theorem b101_189_190 : Done 2 34 [⟨189,190,865,0⟩] :=
  one (R := 865) r101_2180

theorem b101_188_190 : Done 2 34 [⟨188,189,879,0⟩,⟨189,190,865,0⟩] :=
  join b101_188_189 b101_189_190

theorem b101_187_190 : Done 2 34 [⟨187,188,886,0⟩,⟨188,189,879,0⟩,⟨189,190,865,0⟩] :=
  join b101_187_188 b101_188_190

theorem b101_185_190 : Done 2 34 [⟨185,186,908,0⟩,⟨186,187,900,0⟩,⟨187,188,886,0⟩,⟨188,189,879,0⟩,⟨189,190,865,0⟩] :=
  join b101_185_187 b101_187_190

theorem b101_181_190 : Done 2 34 [⟨181,182,953,0⟩,⟨182,183,945,0⟩,⟨183,184,930,0⟩,⟨184,185,922,0⟩,⟨185,186,908,0⟩,⟨186,187,900,0⟩,⟨187,188,886,0⟩,⟨188,189,879,0⟩,⟨189,190,865,0⟩] :=
  join b101_181_185 b101_185_190

theorem b101_173_190 : Done 2 34 [⟨173,174,1055,0⟩,⟨174,175,1046,0⟩,⟨175,176,1028,0⟩,⟨176,177,1019,0⟩,⟨177,178,1002,0⟩,⟨178,179,994,0⟩,⟨179,180,977,0⟩,⟨180,181,969,0⟩,⟨181,182,953,0⟩,⟨182,183,945,0⟩,⟨183,184,930,0⟩,⟨184,185,922,0⟩,⟨185,186,908,0⟩,⟨186,187,900,0⟩,⟨187,188,886,0⟩,⟨188,189,879,0⟩,⟨189,190,865,0⟩] :=
  join b101_173_181 b101_181_190

theorem b101_190_191 : Done 2 34 [⟨190,191,858,0⟩] :=
  one (R := 858) r101_2181

theorem b101_191_192 : Done 2 34 [⟨191,192,845,0⟩] :=
  one (R := 845) r101_2182

theorem b101_190_192 : Done 2 34 [⟨190,191,858,0⟩,⟨191,192,845,0⟩] :=
  join b101_190_191 b101_191_192

theorem b101_192_193 : Done 2 34 [⟨192,193,838,0⟩] :=
  one (R := 838) r101_2183

theorem b101_193_194 : Done 2 34 [⟨193,194,825,0⟩] :=
  one (R := 825) r101_2184

theorem b101_192_194 : Done 2 34 [⟨192,193,838,0⟩,⟨193,194,825,0⟩] :=
  join b101_192_193 b101_193_194

theorem b101_190_194 : Done 2 34 [⟨190,191,858,0⟩,⟨191,192,845,0⟩,⟨192,193,838,0⟩,⟨193,194,825,0⟩] :=
  join b101_190_192 b101_192_194

theorem b101_194_195 : Done 2 34 [⟨194,195,819,0⟩] :=
  one (R := 819) r101_2185

theorem b101_195_196 : Done 2 34 [⟨195,196,806,0⟩] :=
  one (R := 806) r101_2186

theorem b101_194_196 : Done 2 34 [⟨194,195,819,0⟩,⟨195,196,806,0⟩] :=
  join b101_194_195 b101_195_196

theorem b101_196_197 : Done 2 34 [⟨196,197,800,0⟩] :=
  one (R := 800) r101_2187

theorem b101_197_198 : Done 2 34 [⟨197,198,788,0⟩] :=
  one (R := 788) r101_2188

theorem b101_198_199 : Done 2 34 [⟨198,199,782,0⟩] :=
  one (R := 782) r101_2189

theorem b101_197_199 : Done 2 34 [⟨197,198,788,0⟩,⟨198,199,782,0⟩] :=
  join b101_197_198 b101_198_199

theorem b101_196_199 : Done 2 34 [⟨196,197,800,0⟩,⟨197,198,788,0⟩,⟨198,199,782,0⟩] :=
  join b101_196_197 b101_197_199

theorem b101_194_199 : Done 2 34 [⟨194,195,819,0⟩,⟨195,196,806,0⟩,⟨196,197,800,0⟩,⟨197,198,788,0⟩,⟨198,199,782,0⟩] :=
  join b101_194_196 b101_196_199

theorem b101_190_199 : Done 2 34 [⟨190,191,858,0⟩,⟨191,192,845,0⟩,⟨192,193,838,0⟩,⟨193,194,825,0⟩,⟨194,195,819,0⟩,⟨195,196,806,0⟩,⟨196,197,800,0⟩,⟨197,198,788,0⟩,⟨198,199,782,0⟩] :=
  join b101_190_194 b101_194_199

theorem b101_199_200 : Done 2 34 [⟨199,200,770,0⟩] :=
  one (R := 770) r101_2190

theorem b101_200_201 : Done 2 34 [⟨200,201,765,0⟩] :=
  one (R := 765) r101_2191

theorem b101_199_201 : Done 2 34 [⟨199,200,770,0⟩,⟨200,201,765,0⟩] :=
  join b101_199_200 b101_200_201

theorem b101_201_202 : Done 2 34 [⟨201,202,753,0⟩] :=
  one (R := 753) r101_2192

theorem b101_202_203 : Done 2 34 [⟨202,203,748,0⟩] :=
  one (R := 748) r101_2193

theorem b101_201_203 : Done 2 34 [⟨201,202,753,0⟩,⟨202,203,748,0⟩] :=
  join b101_201_202 b101_202_203

theorem b101_199_203 : Done 2 34 [⟨199,200,770,0⟩,⟨200,201,765,0⟩,⟨201,202,753,0⟩,⟨202,203,748,0⟩] :=
  join b101_199_201 b101_201_203

theorem b101_203_204 : Done 2 34 [⟨203,204,737,0⟩] :=
  one (R := 737) r101_2194

theorem b101_204_205 : Done 2 34 [⟨204,205,731,0⟩] :=
  one (R := 731) r101_2195

theorem b101_203_205 : Done 2 34 [⟨203,204,737,0⟩,⟨204,205,731,0⟩] :=
  join b101_203_204 b101_204_205

theorem b101_205_206 : Done 2 34 [⟨205,206,721,0⟩] :=
  one (R := 721) r101_2196

theorem b101_206_207 : Done 2 34 [⟨206,207,716,0⟩] :=
  one (R := 716) r101_2197

theorem b101_207_208 : Done 2 34 [⟨207,208,705,0⟩] :=
  one (R := 705) r101_2198

theorem b101_206_208 : Done 2 34 [⟨206,207,716,0⟩,⟨207,208,705,0⟩] :=
  join b101_206_207 b101_207_208

theorem b101_205_208 : Done 2 34 [⟨205,206,721,0⟩,⟨206,207,716,0⟩,⟨207,208,705,0⟩] :=
  join b101_205_206 b101_206_208

theorem b101_203_208 : Done 2 34 [⟨203,204,737,0⟩,⟨204,205,731,0⟩,⟨205,206,721,0⟩,⟨206,207,716,0⟩,⟨207,208,705,0⟩] :=
  join b101_203_205 b101_205_208

theorem b101_199_208 : Done 2 34 [⟨199,200,770,0⟩,⟨200,201,765,0⟩,⟨201,202,753,0⟩,⟨202,203,748,0⟩,⟨203,204,737,0⟩,⟨204,205,731,0⟩,⟨205,206,721,0⟩,⟨206,207,716,0⟩,⟨207,208,705,0⟩] :=
  join b101_199_203 b101_203_208

theorem b101_190_208 : Done 2 34 [⟨190,191,858,0⟩,⟨191,192,845,0⟩,⟨192,193,838,0⟩,⟨193,194,825,0⟩,⟨194,195,819,0⟩,⟨195,196,806,0⟩,⟨196,197,800,0⟩,⟨197,198,788,0⟩,⟨198,199,782,0⟩,⟨199,200,770,0⟩,⟨200,201,765,0⟩,⟨201,202,753,0⟩,⟨202,203,748,0⟩,⟨203,204,737,0⟩,⟨204,205,731,0⟩,⟨205,206,721,0⟩,⟨206,207,716,0⟩,⟨207,208,705,0⟩] :=
  join b101_190_199 b101_199_208

theorem b101_173_208 : Done 2 34 [⟨173,174,1055,0⟩,⟨174,175,1046,0⟩,⟨175,176,1028,0⟩,⟨176,177,1019,0⟩,⟨177,178,1002,0⟩,⟨178,179,994,0⟩,⟨179,180,977,0⟩,⟨180,181,969,0⟩,⟨181,182,953,0⟩,⟨182,183,945,0⟩,⟨183,184,930,0⟩,⟨184,185,922,0⟩,⟨185,186,908,0⟩,⟨186,187,900,0⟩,⟨187,188,886,0⟩,⟨188,189,879,0⟩,⟨189,190,865,0⟩,⟨190,191,858,0⟩,⟨191,192,845,0⟩,⟨192,193,838,0⟩,⟨193,194,825,0⟩,⟨194,195,819,0⟩,⟨195,196,806,0⟩,⟨196,197,800,0⟩,⟨197,198,788,0⟩,⟨198,199,782,0⟩,⟨199,200,770,0⟩,⟨200,201,765,0⟩,⟨201,202,753,0⟩,⟨202,203,748,0⟩,⟨203,204,737,0⟩,⟨204,205,731,0⟩,⟨205,206,721,0⟩,⟨206,207,716,0⟩,⟨207,208,705,0⟩] :=
  join b101_173_190 b101_190_208

theorem b101_139_208 : Done 2 34 [⟨139,140,1722,0⟩,⟨140,141,1704,0⟩,⟨141,142,1668,0⟩,⟨142,143,1651,0⟩,⟨143,144,1616,0⟩,⟨144,145,1600,0⟩,⟨145,146,1567,0⟩,⟨146,147,1551,0⟩,⟨147,148,1520,0⟩,⟨148,149,1504,0⟩,⟨149,150,1474,0⟩,⟨150,151,1460,0⟩,⟨151,152,1431,0⟩,⟨152,153,1417,0⟩,⟨153,154,1389,0⟩,⟨154,155,1376,0⟩,⟨155,156,1349,0⟩,⟨156,157,1336,0⟩,⟨157,158,1311,0⟩,⟨158,159,1299,0⟩,⟨159,160,1274,0⟩,⟨160,161,1263,0⟩,⟨161,162,1239,0⟩,⟨162,163,1228,0⟩,⟨163,164,1205,0⟩,⟨164,165,1194,0⟩,⟨165,166,1173,0⟩,⟨166,167,1162,0⟩,⟨167,168,1142,0⟩,⟨168,169,1132,0⟩,⟨169,170,1112,0⟩,⟨170,171,1102,0⟩,⟨171,172,1083,0⟩,⟨172,173,1073,0⟩,⟨173,174,1055,0⟩,⟨174,175,1046,0⟩,⟨175,176,1028,0⟩,⟨176,177,1019,0⟩,⟨177,178,1002,0⟩,⟨178,179,994,0⟩,⟨179,180,977,0⟩,⟨180,181,969,0⟩,⟨181,182,953,0⟩,⟨182,183,945,0⟩,⟨183,184,930,0⟩,⟨184,185,922,0⟩,⟨185,186,908,0⟩,⟨186,187,900,0⟩,⟨187,188,886,0⟩,⟨188,189,879,0⟩,⟨189,190,865,0⟩,⟨190,191,858,0⟩,⟨191,192,845,0⟩,⟨192,193,838,0⟩,⟨193,194,825,0⟩,⟨194,195,819,0⟩,⟨195,196,806,0⟩,⟨196,197,800,0⟩,⟨197,198,788,0⟩,⟨198,199,782,0⟩,⟨199,200,770,0⟩,⟨200,201,765,0⟩,⟨201,202,753,0⟩,⟨202,203,748,0⟩,⟨203,204,737,0⟩,⟨204,205,731,0⟩,⟨205,206,721,0⟩,⟨206,207,716,0⟩,⟨207,208,705,0⟩] :=
  join b101_139_173 b101_173_208

theorem b101_208_209 : Done 2 34 [⟨208,209,700,0⟩] :=
  one (R := 700) r101_2199

theorem b101_209_210 : Done 2 34 [⟨209,210,690,0⟩] :=
  one (R := 690) r101_2200

theorem b101_208_210 : Done 2 34 [⟨208,209,700,0⟩,⟨209,210,690,0⟩] :=
  join b101_208_209 b101_209_210

theorem b101_210_211 : Done 2 34 [⟨210,211,685,0⟩] :=
  one (R := 685) r101_2201

theorem b101_211_212 : Done 2 34 [⟨211,212,676,0⟩] :=
  one (R := 676) r101_2202

theorem b101_210_212 : Done 2 34 [⟨210,211,685,0⟩,⟨211,212,676,0⟩] :=
  join b101_210_211 b101_211_212

theorem b101_208_212 : Done 2 34 [⟨208,209,700,0⟩,⟨209,210,690,0⟩,⟨210,211,685,0⟩,⟨211,212,676,0⟩] :=
  join b101_208_210 b101_210_212

theorem b101_212_213 : Done 2 34 [⟨212,213,671,0⟩] :=
  one (R := 671) r101_2203

theorem b101_213_214 : Done 2 34 [⟨213,214,661,0⟩] :=
  one (R := 661) r101_2204

theorem b101_212_214 : Done 2 34 [⟨212,213,671,0⟩,⟨213,214,661,0⟩] :=
  join b101_212_213 b101_213_214

theorem b101_214_215 : Done 2 34 [⟨214,215,657,0⟩] :=
  one (R := 657) r101_2205

theorem b101_215_216 : Done 2 34 [⟨215,216,648,0⟩] :=
  one (R := 648) r101_2206

theorem b101_214_216 : Done 2 34 [⟨214,215,657,0⟩,⟨215,216,648,0⟩] :=
  join b101_214_215 b101_215_216

theorem b101_212_216 : Done 2 34 [⟨212,213,671,0⟩,⟨213,214,661,0⟩,⟨214,215,657,0⟩,⟨215,216,648,0⟩] :=
  join b101_212_214 b101_214_216

theorem b101_208_216 : Done 2 34 [⟨208,209,700,0⟩,⟨209,210,690,0⟩,⟨210,211,685,0⟩,⟨211,212,676,0⟩,⟨212,213,671,0⟩,⟨213,214,661,0⟩,⟨214,215,657,0⟩,⟨215,216,648,0⟩] :=
  join b101_208_212 b101_212_216

theorem b101_216_217 : Done 2 34 [⟨216,217,643,0⟩] :=
  one (R := 643) r101_2207

theorem b101_217_218 : Done 2 34 [⟨217,218,634,0⟩] :=
  one (R := 634) r101_2208

theorem b101_216_218 : Done 2 34 [⟨216,217,643,0⟩,⟨217,218,634,0⟩] :=
  join b101_216_217 b101_217_218

theorem b101_218_219 : Done 2 34 [⟨218,219,630,0⟩] :=
  one (R := 630) r101_2209

theorem b101_219_220 : Done 2 34 [⟨219,220,621,0⟩] :=
  one (R := 621) r101_2210

theorem b101_218_220 : Done 2 34 [⟨218,219,630,0⟩,⟨219,220,621,0⟩] :=
  join b101_218_219 b101_219_220

theorem b101_216_220 : Done 2 34 [⟨216,217,643,0⟩,⟨217,218,634,0⟩,⟨218,219,630,0⟩,⟨219,220,621,0⟩] :=
  join b101_216_218 b101_218_220

theorem b101_220_221 : Done 2 34 [⟨220,221,617,0⟩] :=
  one (R := 617) r101_2211

theorem b101_221_222 : Done 2 34 [⟨221,222,609,0⟩] :=
  one (R := 609) r101_2212

theorem b101_220_222 : Done 2 34 [⟨220,221,617,0⟩,⟨221,222,609,0⟩] :=
  join b101_220_221 b101_221_222

theorem b101_222_223 : Done 2 34 [⟨222,223,605,0⟩] :=
  one (R := 605) r101_2213

theorem b101_223_224 : Done 2 34 [⟨223,224,597,0⟩] :=
  one (R := 597) r101_2214

theorem b101_224_225 : Done 2 34 [⟨224,225,593,0⟩] :=
  one (R := 593) r101_2215

theorem b101_223_225 : Done 2 34 [⟨223,224,597,0⟩,⟨224,225,593,0⟩] :=
  join b101_223_224 b101_224_225

theorem b101_222_225 : Done 2 34 [⟨222,223,605,0⟩,⟨223,224,597,0⟩,⟨224,225,593,0⟩] :=
  join b101_222_223 b101_223_225

theorem b101_220_225 : Done 2 34 [⟨220,221,617,0⟩,⟨221,222,609,0⟩,⟨222,223,605,0⟩,⟨223,224,597,0⟩,⟨224,225,593,0⟩] :=
  join b101_220_222 b101_222_225

theorem b101_216_225 : Done 2 34 [⟨216,217,643,0⟩,⟨217,218,634,0⟩,⟨218,219,630,0⟩,⟨219,220,621,0⟩,⟨220,221,617,0⟩,⟨221,222,609,0⟩,⟨222,223,605,0⟩,⟨223,224,597,0⟩,⟨224,225,593,0⟩] :=
  join b101_216_220 b101_220_225

theorem b101_208_225 : Done 2 34 [⟨208,209,700,0⟩,⟨209,210,690,0⟩,⟨210,211,685,0⟩,⟨211,212,676,0⟩,⟨212,213,671,0⟩,⟨213,214,661,0⟩,⟨214,215,657,0⟩,⟨215,216,648,0⟩,⟨216,217,643,0⟩,⟨217,218,634,0⟩,⟨218,219,630,0⟩,⟨219,220,621,0⟩,⟨220,221,617,0⟩,⟨221,222,609,0⟩,⟨222,223,605,0⟩,⟨223,224,597,0⟩,⟨224,225,593,0⟩] :=
  join b101_208_216 b101_216_225

theorem b101_225_226 : Done 2 34 [⟨225,226,585,0⟩] :=
  one (R := 585) r101_2216

theorem b101_226_227 : Done 2 34 [⟨226,227,581,0⟩] :=
  one (R := 581) r101_2217

theorem b101_225_227 : Done 2 34 [⟨225,226,585,0⟩,⟨226,227,581,0⟩] :=
  join b101_225_226 b101_226_227

theorem b101_227_228 : Done 2 34 [⟨227,228,573,0⟩] :=
  one (R := 573) r101_2218

theorem b101_228_229 : Done 2 34 [⟨228,229,570,0⟩] :=
  one (R := 570) r101_2219

theorem b101_227_229 : Done 2 34 [⟨227,228,573,0⟩,⟨228,229,570,0⟩] :=
  join b101_227_228 b101_228_229

theorem b101_225_229 : Done 2 34 [⟨225,226,585,0⟩,⟨226,227,581,0⟩,⟨227,228,573,0⟩,⟨228,229,570,0⟩] :=
  join b101_225_227 b101_227_229

theorem b101_229_230 : Done 2 34 [⟨229,230,562,0⟩] :=
  one (R := 562) r101_2220

theorem b101_230_231 : Done 2 34 [⟨230,231,559,0⟩] :=
  one (R := 559) r101_2221

theorem b101_229_231 : Done 2 34 [⟨229,230,562,0⟩,⟨230,231,559,0⟩] :=
  join b101_229_230 b101_230_231

theorem b101_231_232 : Done 2 34 [⟨231,232,551,0⟩] :=
  one (R := 551) r101_2222

theorem b101_232_233 : Done 2 34 [⟨232,233,548,0⟩] :=
  one (R := 548) r101_2223

theorem b101_233_234 : Done 2 34 [⟨233,234,541,0⟩] :=
  one (R := 541) r101_2224

theorem b101_232_234 : Done 2 34 [⟨232,233,548,0⟩,⟨233,234,541,0⟩] :=
  join b101_232_233 b101_233_234

theorem b101_231_234 : Done 2 34 [⟨231,232,551,0⟩,⟨232,233,548,0⟩,⟨233,234,541,0⟩] :=
  join b101_231_232 b101_232_234

theorem b101_229_234 : Done 2 34 [⟨229,230,562,0⟩,⟨230,231,559,0⟩,⟨231,232,551,0⟩,⟨232,233,548,0⟩,⟨233,234,541,0⟩] :=
  join b101_229_231 b101_231_234

theorem b101_225_234 : Done 2 34 [⟨225,226,585,0⟩,⟨226,227,581,0⟩,⟨227,228,573,0⟩,⟨228,229,570,0⟩,⟨229,230,562,0⟩,⟨230,231,559,0⟩,⟨231,232,551,0⟩,⟨232,233,548,0⟩,⟨233,234,541,0⟩] :=
  join b101_225_229 b101_229_234

theorem b101_234_235 : Done 2 34 [⟨234,235,537,0⟩] :=
  one (R := 537) r101_2225

theorem b101_235_236 : Done 2 34 [⟨235,236,530,0⟩] :=
  one (R := 530) r101_2226

theorem b101_234_236 : Done 2 34 [⟨234,235,537,0⟩,⟨235,236,530,0⟩] :=
  join b101_234_235 b101_235_236

theorem b101_236_237 : Done 2 34 [⟨236,237,527,0⟩] :=
  one (R := 527) r101_2227

theorem b101_237_238 : Done 2 34 [⟨237,238,520,0⟩] :=
  one (R := 520) r101_2228

theorem b101_236_238 : Done 2 34 [⟨236,237,527,0⟩,⟨237,238,520,0⟩] :=
  join b101_236_237 b101_237_238

theorem b101_234_238 : Done 2 34 [⟨234,235,537,0⟩,⟨235,236,530,0⟩,⟨236,237,527,0⟩,⟨237,238,520,0⟩] :=
  join b101_234_236 b101_236_238

theorem b101_238_239 : Done 2 34 [⟨238,239,517,0⟩] :=
  one (R := 517) r101_2229

theorem b101_239_240 : Done 2 34 [⟨239,240,511,0⟩] :=
  one (R := 511) r101_2230

theorem b101_238_240 : Done 2 34 [⟨238,239,517,0⟩,⟨239,240,511,0⟩] :=
  join b101_238_239 b101_239_240

theorem b101_240_241 : Done 2 34 [⟨240,241,508,0⟩] :=
  one (R := 508) r101_2231

theorem b101_241_242 : Done 2 34 [⟨241,242,501,0⟩] :=
  one (R := 501) r101_2232

theorem b101_242_243 : Done 2 34 [⟨242,243,498,0⟩] :=
  one (R := 498) r101_2233

theorem b101_241_243 : Done 2 34 [⟨241,242,501,0⟩,⟨242,243,498,0⟩] :=
  join b101_241_242 b101_242_243

theorem b101_240_243 : Done 2 34 [⟨240,241,508,0⟩,⟨241,242,501,0⟩,⟨242,243,498,0⟩] :=
  join b101_240_241 b101_241_243

theorem b101_238_243 : Done 2 34 [⟨238,239,517,0⟩,⟨239,240,511,0⟩,⟨240,241,508,0⟩,⟨241,242,501,0⟩,⟨242,243,498,0⟩] :=
  join b101_238_240 b101_240_243

theorem b101_234_243 : Done 2 34 [⟨234,235,537,0⟩,⟨235,236,530,0⟩,⟨236,237,527,0⟩,⟨237,238,520,0⟩,⟨238,239,517,0⟩,⟨239,240,511,0⟩,⟨240,241,508,0⟩,⟨241,242,501,0⟩,⟨242,243,498,0⟩] :=
  join b101_234_238 b101_238_243

theorem b101_225_243 : Done 2 34 [⟨225,226,585,0⟩,⟨226,227,581,0⟩,⟨227,228,573,0⟩,⟨228,229,570,0⟩,⟨229,230,562,0⟩,⟨230,231,559,0⟩,⟨231,232,551,0⟩,⟨232,233,548,0⟩,⟨233,234,541,0⟩,⟨234,235,537,0⟩,⟨235,236,530,0⟩,⟨236,237,527,0⟩,⟨237,238,520,0⟩,⟨238,239,517,0⟩,⟨239,240,511,0⟩,⟨240,241,508,0⟩,⟨241,242,501,0⟩,⟨242,243,498,0⟩] :=
  join b101_225_234 b101_234_243

theorem b101_208_243 : Done 2 34 [⟨208,209,700,0⟩,⟨209,210,690,0⟩,⟨210,211,685,0⟩,⟨211,212,676,0⟩,⟨212,213,671,0⟩,⟨213,214,661,0⟩,⟨214,215,657,0⟩,⟨215,216,648,0⟩,⟨216,217,643,0⟩,⟨217,218,634,0⟩,⟨218,219,630,0⟩,⟨219,220,621,0⟩,⟨220,221,617,0⟩,⟨221,222,609,0⟩,⟨222,223,605,0⟩,⟨223,224,597,0⟩,⟨224,225,593,0⟩,⟨225,226,585,0⟩,⟨226,227,581,0⟩,⟨227,228,573,0⟩,⟨228,229,570,0⟩,⟨229,230,562,0⟩,⟨230,231,559,0⟩,⟨231,232,551,0⟩,⟨232,233,548,0⟩,⟨233,234,541,0⟩,⟨234,235,537,0⟩,⟨235,236,530,0⟩,⟨236,237,527,0⟩,⟨237,238,520,0⟩,⟨238,239,517,0⟩,⟨239,240,511,0⟩,⟨240,241,508,0⟩,⟨241,242,501,0⟩,⟨242,243,498,0⟩] :=
  join b101_208_225 b101_225_243

theorem b101_243_244 : Done 2 34 [⟨243,244,492,0⟩] :=
  one (R := 492) r101_2234

theorem b101_244_245 : Done 2 34 [⟨244,245,489,0⟩] :=
  one (R := 489) r101_2235

theorem b101_243_245 : Done 2 34 [⟨243,244,492,0⟩,⟨244,245,489,0⟩] :=
  join b101_243_244 b101_244_245

theorem b101_245_246 : Done 2 34 [⟨245,246,483,0⟩] :=
  one (R := 483) r101_2236

theorem b101_246_247 : Done 2 34 [⟨246,247,480,0⟩] :=
  one (R := 480) r101_2237

theorem b101_245_247 : Done 2 34 [⟨245,246,483,0⟩,⟨246,247,480,0⟩] :=
  join b101_245_246 b101_246_247

theorem b101_243_247 : Done 2 34 [⟨243,244,492,0⟩,⟨244,245,489,0⟩,⟨245,246,483,0⟩,⟨246,247,480,0⟩] :=
  join b101_243_245 b101_245_247

theorem b101_247_248 : Done 2 34 [⟨247,248,474,0⟩] :=
  one (R := 474) r101_2238

theorem b101_248_249 : Done 2 34 [⟨248,249,471,0⟩] :=
  one (R := 471) r101_2239

theorem b101_247_249 : Done 2 34 [⟨247,248,474,0⟩,⟨248,249,471,0⟩] :=
  join b101_247_248 b101_248_249

theorem b101_249_250 : Done 2 34 [⟨249,250,466,0⟩] :=
  one (R := 466) r101_2240

theorem b101_250_251 : Done 2 34 [⟨250,251,463,0⟩] :=
  one (R := 463) r101_2241

theorem b101_249_251 : Done 2 34 [⟨249,250,466,0⟩,⟨250,251,463,0⟩] :=
  join b101_249_250 b101_250_251

theorem b101_247_251 : Done 2 34 [⟨247,248,474,0⟩,⟨248,249,471,0⟩,⟨249,250,466,0⟩,⟨250,251,463,0⟩] :=
  join b101_247_249 b101_249_251

theorem b101_243_251 : Done 2 34 [⟨243,244,492,0⟩,⟨244,245,489,0⟩,⟨245,246,483,0⟩,⟨246,247,480,0⟩,⟨247,248,474,0⟩,⟨248,249,471,0⟩,⟨249,250,466,0⟩,⟨250,251,463,0⟩] :=
  join b101_243_247 b101_247_251

theorem b101_251_252 : Done 2 34 [⟨251,252,458,0⟩] :=
  one (R := 458) r101_2242

theorem b101_252_253 : Done 2 34 [⟨252,253,455,0⟩] :=
  one (R := 455) r101_2243

theorem b101_251_253 : Done 2 34 [⟨251,252,458,0⟩,⟨252,253,455,0⟩] :=
  join b101_251_252 b101_252_253

theorem b101_253_254 : Done 2 34 [⟨253,254,449,0⟩] :=
  one (R := 449) r101_2244

theorem b101_254_255 : Done 2 34 [⟨254,255,447,0⟩] :=
  one (R := 447) r101_2245

theorem b101_253_255 : Done 2 34 [⟨253,254,449,0⟩,⟨254,255,447,0⟩] :=
  join b101_253_254 b101_254_255

theorem b101_251_255 : Done 2 34 [⟨251,252,458,0⟩,⟨252,253,455,0⟩,⟨253,254,449,0⟩,⟨254,255,447,0⟩] :=
  join b101_251_253 b101_253_255

theorem b101_255_256 : Done 2 34 [⟨255,256,442,0⟩] :=
  one (R := 442) r101_2246

theorem b101_256_257 : Done 2 34 [⟨256,257,439,0⟩] :=
  one (R := 439) r101_2247

theorem b101_255_257 : Done 2 34 [⟨255,256,442,0⟩,⟨256,257,439,0⟩] :=
  join b101_255_256 b101_256_257

theorem b101_257_258 : Done 2 34 [⟨257,258,434,0⟩] :=
  one (R := 434) r101_2248

theorem b101_258_259 : Done 2 34 [⟨258,259,431,0⟩] :=
  one (R := 431) r101_2249

theorem b101_259_260 : Done 2 34 [⟨259,260,426,0⟩] :=
  one (R := 426) r101_2250

theorem b101_258_260 : Done 2 34 [⟨258,259,431,0⟩,⟨259,260,426,0⟩] :=
  join b101_258_259 b101_259_260

theorem b101_257_260 : Done 2 34 [⟨257,258,434,0⟩,⟨258,259,431,0⟩,⟨259,260,426,0⟩] :=
  join b101_257_258 b101_258_260

theorem b101_255_260 : Done 2 34 [⟨255,256,442,0⟩,⟨256,257,439,0⟩,⟨257,258,434,0⟩,⟨258,259,431,0⟩,⟨259,260,426,0⟩] :=
  join b101_255_257 b101_257_260

theorem b101_251_260 : Done 2 34 [⟨251,252,458,0⟩,⟨252,253,455,0⟩,⟨253,254,449,0⟩,⟨254,255,447,0⟩,⟨255,256,442,0⟩,⟨256,257,439,0⟩,⟨257,258,434,0⟩,⟨258,259,431,0⟩,⟨259,260,426,0⟩] :=
  join b101_251_255 b101_255_260

theorem b101_243_260 : Done 2 34 [⟨243,244,492,0⟩,⟨244,245,489,0⟩,⟨245,246,483,0⟩,⟨246,247,480,0⟩,⟨247,248,474,0⟩,⟨248,249,471,0⟩,⟨249,250,466,0⟩,⟨250,251,463,0⟩,⟨251,252,458,0⟩,⟨252,253,455,0⟩,⟨253,254,449,0⟩,⟨254,255,447,0⟩,⟨255,256,442,0⟩,⟨256,257,439,0⟩,⟨257,258,434,0⟩,⟨258,259,431,0⟩,⟨259,260,426,0⟩] :=
  join b101_243_251 b101_251_260

theorem b101_260_261 : Done 2 34 [⟨260,261,424,0⟩] :=
  one (R := 424) r101_2251

theorem b101_261_262 : Done 2 34 [⟨261,262,419,0⟩] :=
  one (R := 419) r101_2252

theorem b101_260_262 : Done 2 34 [⟨260,261,424,0⟩,⟨261,262,419,0⟩] :=
  join b101_260_261 b101_261_262

theorem b101_262_263 : Done 2 34 [⟨262,263,417,0⟩] :=
  one (R := 417) r101_2253

theorem b101_263_264 : Done 2 34 [⟨263,264,412,0⟩] :=
  one (R := 412) r101_2254

theorem b101_262_264 : Done 2 34 [⟨262,263,417,0⟩,⟨263,264,412,0⟩] :=
  join b101_262_263 b101_263_264

theorem b101_260_264 : Done 2 34 [⟨260,261,424,0⟩,⟨261,262,419,0⟩,⟨262,263,417,0⟩,⟨263,264,412,0⟩] :=
  join b101_260_262 b101_262_264

theorem b101_264_265 : Done 2 34 [⟨264,265,410,0⟩] :=
  one (R := 410) r101_2255

theorem b101_265_266 : Done 2 34 [⟨265,266,405,0⟩] :=
  one (R := 405) r101_2256

theorem b101_264_266 : Done 2 34 [⟨264,265,410,0⟩,⟨265,266,405,0⟩] :=
  join b101_264_265 b101_265_266

theorem b101_266_267 : Done 2 34 [⟨266,267,403,0⟩] :=
  one (R := 403) r101_2257

theorem b101_267_268 : Done 2 34 [⟨267,268,398,0⟩] :=
  one (R := 398) r101_2258

theorem b101_268_269 : Done 2 34 [⟨268,269,396,0⟩] :=
  one (R := 396) r101_2259

theorem b101_267_269 : Done 2 34 [⟨267,268,398,0⟩,⟨268,269,396,0⟩] :=
  join b101_267_268 b101_268_269

theorem b101_266_269 : Done 2 34 [⟨266,267,403,0⟩,⟨267,268,398,0⟩,⟨268,269,396,0⟩] :=
  join b101_266_267 b101_267_269

theorem b101_264_269 : Done 2 34 [⟨264,265,410,0⟩,⟨265,266,405,0⟩,⟨266,267,403,0⟩,⟨267,268,398,0⟩,⟨268,269,396,0⟩] :=
  join b101_264_266 b101_266_269

theorem b101_260_269 : Done 2 34 [⟨260,261,424,0⟩,⟨261,262,419,0⟩,⟨262,263,417,0⟩,⟨263,264,412,0⟩,⟨264,265,410,0⟩,⟨265,266,405,0⟩,⟨266,267,403,0⟩,⟨267,268,398,0⟩,⟨268,269,396,0⟩] :=
  join b101_260_264 b101_264_269

theorem b101_269_270 : Done 2 34 [⟨269,270,392,0⟩] :=
  one (R := 392) r101_2260

theorem b101_270_271 : Done 2 34 [⟨270,271,389,0⟩] :=
  one (R := 389) r101_2261

theorem b101_269_271 : Done 2 34 [⟨269,270,392,0⟩,⟨270,271,389,0⟩] :=
  join b101_269_270 b101_270_271

theorem b101_271_272 : Done 2 34 [⟨271,272,385,0⟩] :=
  one (R := 385) r101_2262

theorem b101_272_273 : Done 2 34 [⟨272,273,383,0⟩] :=
  one (R := 383) r101_2263

theorem b101_271_273 : Done 2 34 [⟨271,272,385,0⟩,⟨272,273,383,0⟩] :=
  join b101_271_272 b101_272_273

theorem b101_269_273 : Done 2 34 [⟨269,270,392,0⟩,⟨270,271,389,0⟩,⟨271,272,385,0⟩,⟨272,273,383,0⟩] :=
  join b101_269_271 b101_271_273

theorem b101_273_274 : Done 2 34 [⟨273,274,379,0⟩] :=
  one (R := 379) r101_2264

theorem b101_274_275 : Done 2 34 [⟨274,275,377,0⟩] :=
  one (R := 377) r101_2265

theorem b101_273_275 : Done 2 34 [⟨273,274,379,0⟩,⟨274,275,377,0⟩] :=
  join b101_273_274 b101_274_275

theorem b101_275_276 : Done 2 34 [⟨275,276,373,0⟩] :=
  one (R := 373) r101_2266

theorem b101_276_277 : Done 2 34 [⟨276,277,371,0⟩] :=
  one (R := 371) r101_2267

theorem b101_277_278 : Done 2 34 [⟨277,278,367,0⟩] :=
  one (R := 367) r101_2268

theorem b101_276_278 : Done 2 34 [⟨276,277,371,0⟩,⟨277,278,367,0⟩] :=
  join b101_276_277 b101_277_278

theorem b101_275_278 : Done 2 34 [⟨275,276,373,0⟩,⟨276,277,371,0⟩,⟨277,278,367,0⟩] :=
  join b101_275_276 b101_276_278

theorem b101_273_278 : Done 2 34 [⟨273,274,379,0⟩,⟨274,275,377,0⟩,⟨275,276,373,0⟩,⟨276,277,371,0⟩,⟨277,278,367,0⟩] :=
  join b101_273_275 b101_275_278

theorem b101_269_278 : Done 2 34 [⟨269,270,392,0⟩,⟨270,271,389,0⟩,⟨271,272,385,0⟩,⟨272,273,383,0⟩,⟨273,274,379,0⟩,⟨274,275,377,0⟩,⟨275,276,373,0⟩,⟨276,277,371,0⟩,⟨277,278,367,0⟩] :=
  join b101_269_273 b101_273_278

theorem b101_260_278 : Done 2 34 [⟨260,261,424,0⟩,⟨261,262,419,0⟩,⟨262,263,417,0⟩,⟨263,264,412,0⟩,⟨264,265,410,0⟩,⟨265,266,405,0⟩,⟨266,267,403,0⟩,⟨267,268,398,0⟩,⟨268,269,396,0⟩,⟨269,270,392,0⟩,⟨270,271,389,0⟩,⟨271,272,385,0⟩,⟨272,273,383,0⟩,⟨273,274,379,0⟩,⟨274,275,377,0⟩,⟨275,276,373,0⟩,⟨276,277,371,0⟩,⟨277,278,367,0⟩] :=
  join b101_260_269 b101_269_278

theorem b101_243_278 : Done 2 34 [⟨243,244,492,0⟩,⟨244,245,489,0⟩,⟨245,246,483,0⟩,⟨246,247,480,0⟩,⟨247,248,474,0⟩,⟨248,249,471,0⟩,⟨249,250,466,0⟩,⟨250,251,463,0⟩,⟨251,252,458,0⟩,⟨252,253,455,0⟩,⟨253,254,449,0⟩,⟨254,255,447,0⟩,⟨255,256,442,0⟩,⟨256,257,439,0⟩,⟨257,258,434,0⟩,⟨258,259,431,0⟩,⟨259,260,426,0⟩,⟨260,261,424,0⟩,⟨261,262,419,0⟩,⟨262,263,417,0⟩,⟨263,264,412,0⟩,⟨264,265,410,0⟩,⟨265,266,405,0⟩,⟨266,267,403,0⟩,⟨267,268,398,0⟩,⟨268,269,396,0⟩,⟨269,270,392,0⟩,⟨270,271,389,0⟩,⟨271,272,385,0⟩,⟨272,273,383,0⟩,⟨273,274,379,0⟩,⟨274,275,377,0⟩,⟨275,276,373,0⟩,⟨276,277,371,0⟩,⟨277,278,367,0⟩] :=
  join b101_243_260 b101_260_278

theorem b101_208_278 : Done 2 34 [⟨208,209,700,0⟩,⟨209,210,690,0⟩,⟨210,211,685,0⟩,⟨211,212,676,0⟩,⟨212,213,671,0⟩,⟨213,214,661,0⟩,⟨214,215,657,0⟩,⟨215,216,648,0⟩,⟨216,217,643,0⟩,⟨217,218,634,0⟩,⟨218,219,630,0⟩,⟨219,220,621,0⟩,⟨220,221,617,0⟩,⟨221,222,609,0⟩,⟨222,223,605,0⟩,⟨223,224,597,0⟩,⟨224,225,593,0⟩,⟨225,226,585,0⟩,⟨226,227,581,0⟩,⟨227,228,573,0⟩,⟨228,229,570,0⟩,⟨229,230,562,0⟩,⟨230,231,559,0⟩,⟨231,232,551,0⟩,⟨232,233,548,0⟩,⟨233,234,541,0⟩,⟨234,235,537,0⟩,⟨235,236,530,0⟩,⟨236,237,527,0⟩,⟨237,238,520,0⟩,⟨238,239,517,0⟩,⟨239,240,511,0⟩,⟨240,241,508,0⟩,⟨241,242,501,0⟩,⟨242,243,498,0⟩,⟨243,244,492,0⟩,⟨244,245,489,0⟩,⟨245,246,483,0⟩,⟨246,247,480,0⟩,⟨247,248,474,0⟩,⟨248,249,471,0⟩,⟨249,250,466,0⟩,⟨250,251,463,0⟩,⟨251,252,458,0⟩,⟨252,253,455,0⟩,⟨253,254,449,0⟩,⟨254,255,447,0⟩,⟨255,256,442,0⟩,⟨256,257,439,0⟩,⟨257,258,434,0⟩,⟨258,259,431,0⟩,⟨259,260,426,0⟩,⟨260,261,424,0⟩,⟨261,262,419,0⟩,⟨262,263,417,0⟩,⟨263,264,412,0⟩,⟨264,265,410,0⟩,⟨265,266,405,0⟩,⟨266,267,403,0⟩,⟨267,268,398,0⟩,⟨268,269,396,0⟩,⟨269,270,392,0⟩,⟨270,271,389,0⟩,⟨271,272,385,0⟩,⟨272,273,383,0⟩,⟨273,274,379,0⟩,⟨274,275,377,0⟩,⟨275,276,373,0⟩,⟨276,277,371,0⟩,⟨277,278,367,0⟩] :=
  join b101_208_243 b101_243_278

theorem b101_139_278 : Done 2 34 [⟨139,140,1722,0⟩,⟨140,141,1704,0⟩,⟨141,142,1668,0⟩,⟨142,143,1651,0⟩,⟨143,144,1616,0⟩,⟨144,145,1600,0⟩,⟨145,146,1567,0⟩,⟨146,147,1551,0⟩,⟨147,148,1520,0⟩,⟨148,149,1504,0⟩,⟨149,150,1474,0⟩,⟨150,151,1460,0⟩,⟨151,152,1431,0⟩,⟨152,153,1417,0⟩,⟨153,154,1389,0⟩,⟨154,155,1376,0⟩,⟨155,156,1349,0⟩,⟨156,157,1336,0⟩,⟨157,158,1311,0⟩,⟨158,159,1299,0⟩,⟨159,160,1274,0⟩,⟨160,161,1263,0⟩,⟨161,162,1239,0⟩,⟨162,163,1228,0⟩,⟨163,164,1205,0⟩,⟨164,165,1194,0⟩,⟨165,166,1173,0⟩,⟨166,167,1162,0⟩,⟨167,168,1142,0⟩,⟨168,169,1132,0⟩,⟨169,170,1112,0⟩,⟨170,171,1102,0⟩,⟨171,172,1083,0⟩,⟨172,173,1073,0⟩,⟨173,174,1055,0⟩,⟨174,175,1046,0⟩,⟨175,176,1028,0⟩,⟨176,177,1019,0⟩,⟨177,178,1002,0⟩,⟨178,179,994,0⟩,⟨179,180,977,0⟩,⟨180,181,969,0⟩,⟨181,182,953,0⟩,⟨182,183,945,0⟩,⟨183,184,930,0⟩,⟨184,185,922,0⟩,⟨185,186,908,0⟩,⟨186,187,900,0⟩,⟨187,188,886,0⟩,⟨188,189,879,0⟩,⟨189,190,865,0⟩,⟨190,191,858,0⟩,⟨191,192,845,0⟩,⟨192,193,838,0⟩,⟨193,194,825,0⟩,⟨194,195,819,0⟩,⟨195,196,806,0⟩,⟨196,197,800,0⟩,⟨197,198,788,0⟩,⟨198,199,782,0⟩,⟨199,200,770,0⟩,⟨200,201,765,0⟩,⟨201,202,753,0⟩,⟨202,203,748,0⟩,⟨203,204,737,0⟩,⟨204,205,731,0⟩,⟨205,206,721,0⟩,⟨206,207,716,0⟩,⟨207,208,705,0⟩,⟨208,209,700,0⟩,⟨209,210,690,0⟩,⟨210,211,685,0⟩,⟨211,212,676,0⟩,⟨212,213,671,0⟩,⟨213,214,661,0⟩,⟨214,215,657,0⟩,⟨215,216,648,0⟩,⟨216,217,643,0⟩,⟨217,218,634,0⟩,⟨218,219,630,0⟩,⟨219,220,621,0⟩,⟨220,221,617,0⟩,⟨221,222,609,0⟩,⟨222,223,605,0⟩,⟨223,224,597,0⟩,⟨224,225,593,0⟩,⟨225,226,585,0⟩,⟨226,227,581,0⟩,⟨227,228,573,0⟩,⟨228,229,570,0⟩,⟨229,230,562,0⟩,⟨230,231,559,0⟩,⟨231,232,551,0⟩,⟨232,233,548,0⟩,⟨233,234,541,0⟩,⟨234,235,537,0⟩,⟨235,236,530,0⟩,⟨236,237,527,0⟩,⟨237,238,520,0⟩,⟨238,239,517,0⟩,⟨239,240,511,0⟩,⟨240,241,508,0⟩,⟨241,242,501,0⟩,⟨242,243,498,0⟩,⟨243,244,492,0⟩,⟨244,245,489,0⟩,⟨245,246,483,0⟩,⟨246,247,480,0⟩,⟨247,248,474,0⟩,⟨248,249,471,0⟩,⟨249,250,466,0⟩,⟨250,251,463,0⟩,⟨251,252,458,0⟩,⟨252,253,455,0⟩,⟨253,254,449,0⟩,⟨254,255,447,0⟩,⟨255,256,442,0⟩,⟨256,257,439,0⟩,⟨257,258,434,0⟩,⟨258,259,431,0⟩,⟨259,260,426,0⟩,⟨260,261,424,0⟩,⟨261,262,419,0⟩,⟨262,263,417,0⟩,⟨263,264,412,0⟩,⟨264,265,410,0⟩,⟨265,266,405,0⟩,⟨266,267,403,0⟩,⟨267,268,398,0⟩,⟨268,269,396,0⟩,⟨269,270,392,0⟩,⟨270,271,389,0⟩,⟨271,272,385,0⟩,⟨272,273,383,0⟩,⟨273,274,379,0⟩,⟨274,275,377,0⟩,⟨275,276,373,0⟩,⟨276,277,371,0⟩,⟨277,278,367,0⟩] :=
  join b101_139_208 b101_208_278

theorem b101_0_278 : Done 2 34 [⟨0,1,1368549052,1553043⟩,⟨1,2,36608156,694542⟩,⟨2,3,17170770,586995⟩,⟨3,4,6210503,468260⟩,⟨4,5,4264693,430736⟩,⟨5,6,2332116,376668⟩,⟨6,7,1815786,356292⟩,⟨7,8,1181334,323831⟩,⟨8,9,979253,310608⟩,⟨9,10,701237,288392⟩,⟨10,11,603526,278934⟩,⟨11,12,459311,262512⟩,⟨12,13,405327,255318⟩,⟨13,14,321733,242544⟩,⟨14,15,289038,236836⟩,⟨15,16,236613,226534⟩,⟨16,17,215436,221863⟩,⟨17,18,180567,213326⟩,⟨18,19,166128,0⟩,⟨19,20,141854,0⟩,⟨20,21,131603,0⟩,⟨21,22,114078,0⟩,⟨22,23,106559,0⟩,⟨23,24,93525,0⟩,⟨24,25,87858,0⟩,⟨25,26,77921,0⟩,⟨26,27,73552,0⟩,⟨27,28,65816,0⟩,⟨28,29,62383,0⟩,⟨29,30,56251,0⟩,⟨30,31,53507,0⟩,⟨31,32,48571,0⟩,⟨32,33,46347,0⟩,⟨33,34,42319,0⟩,⟨34,35,40492,0⟩,⟨35,36,37166,0⟩,⟨36,37,35649,0⟩,⟨37,38,32872,0⟩,⟨38,39,31600,0⟩,⟨39,40,29260,0⟩,⟨40,41,28183,0⟩,⟨41,42,26194,0⟩,⟨42,43,25275,0⟩,⟨43,44,23572,0⟩,⟨44,45,22782,0⟩,⟨45,46,21312,0⟩,⟨46,47,20628,0⟩,⟨47,48,19353,0⟩,⟨48,49,18757,0⟩,⟨49,50,17643,0⟩,⟨50,51,17122,0⟩,⟨51,52,16144,0⟩,⟨52,53,15685,0⟩,⟨53,54,14821,0⟩,⟨54,55,14415,0⟩,⟨55,56,13650,0⟩,⟨56,57,13289,0⟩,⟨57,58,12608,0⟩,⟨58,59,12286,0⟩,⟨59,60,11677,0⟩,⟨60,61,11388,0⟩,⟨61,62,10842,0⟩,⟨62,63,10583,0⟩,⟨63,64,10091,0⟩,⟨64,65,9857,0⟩,⟨65,66,9412,0⟩,⟨66,67,9201,0⟩,⟨67,68,8798,0⟩,⟨68,69,8606,0⟩,⟨69,70,8240,0⟩,⟨70,71,8065,0⟩,⟨71,72,7731,0⟩,⟨72,73,7572,0⟩,⟨73,74,7267,0⟩,⟨74,75,7121,0⟩,⟨75,76,6842,0⟩,⟨76,77,6708,0⟩,⟨77,78,6452,0⟩,⟨78,79,6329,0⟩,⟨79,80,6093,0⟩,⟨80,81,5980,0⟩,⟨81,82,5762,0⟩,⟨82,83,5658,0⟩,⟨83,84,5457,0⟩,⟨84,85,5360,0⟩,⟨85,86,5175,0⟩,⟨86,87,5085,0⟩,⟨87,88,4913,0⟩,⟨88,89,4830,0⟩,⟨89,90,4670,0⟩,⟨90,91,4592,0⟩,⟨91,92,4443,0⟩,⟨92,93,4372,0⟩,⟨93,94,4233,0⟩,⟨94,95,4166,0⟩,⟨95,96,4036,0⟩,⟨96,97,3974,0⟩,⟨97,98,3853,0⟩,⟨98,99,3794,0⟩,⟨99,100,3681,0⟩,⟨100,101,3626,0⟩,⟨101,102,3520,0⟩,⟨102,103,3468,0⟩,⟨103,104,3369,0⟩,⟨104,105,3321,0⟩,⟨105,106,3227,0⟩,⟨106,107,3182,0⟩,⟨107,108,3094,0⟩,⟨108,109,3051,0⟩,⟨109,110,2968,0⟩,⟨110,111,2928,0⟩,⟨111,112,2850,0⟩,⟨112,113,2812,0⟩,⟨113,114,2738,0⟩,⟨114,115,2703,0⟩,⟨115,116,2633,0⟩,⟨116,117,2599,0⟩,⟨117,118,2533,0⟩,⟨118,119,2501,0⟩,⟨119,120,2439,0⟩,⟨120,121,2409,0⟩,⟨121,122,2350,0⟩,⟨122,123,2321,0⟩,⟨123,124,2265,0⟩,⟨124,125,2238,0⟩,⟨125,126,2185,0⟩,⟨126,127,2159,0⟩,⟨127,128,2108,0⟩,⟨128,129,2084,0⟩,⟨129,130,2036,0⟩,⟨130,131,2013,0⟩,⟨131,132,1967,0⟩,⟨132,133,1945,0⟩,⟨133,134,1901,0⟩,⟨134,135,1880,0⟩,⟨135,136,1839,0⟩,⟨136,137,1819,0⟩,⟨137,138,1779,0⟩,⟨138,139,1760,0⟩,⟨139,140,1722,0⟩,⟨140,141,1704,0⟩,⟨141,142,1668,0⟩,⟨142,143,1651,0⟩,⟨143,144,1616,0⟩,⟨144,145,1600,0⟩,⟨145,146,1567,0⟩,⟨146,147,1551,0⟩,⟨147,148,1520,0⟩,⟨148,149,1504,0⟩,⟨149,150,1474,0⟩,⟨150,151,1460,0⟩,⟨151,152,1431,0⟩,⟨152,153,1417,0⟩,⟨153,154,1389,0⟩,⟨154,155,1376,0⟩,⟨155,156,1349,0⟩,⟨156,157,1336,0⟩,⟨157,158,1311,0⟩,⟨158,159,1299,0⟩,⟨159,160,1274,0⟩,⟨160,161,1263,0⟩,⟨161,162,1239,0⟩,⟨162,163,1228,0⟩,⟨163,164,1205,0⟩,⟨164,165,1194,0⟩,⟨165,166,1173,0⟩,⟨166,167,1162,0⟩,⟨167,168,1142,0⟩,⟨168,169,1132,0⟩,⟨169,170,1112,0⟩,⟨170,171,1102,0⟩,⟨171,172,1083,0⟩,⟨172,173,1073,0⟩,⟨173,174,1055,0⟩,⟨174,175,1046,0⟩,⟨175,176,1028,0⟩,⟨176,177,1019,0⟩,⟨177,178,1002,0⟩,⟨178,179,994,0⟩,⟨179,180,977,0⟩,⟨180,181,969,0⟩,⟨181,182,953,0⟩,⟨182,183,945,0⟩,⟨183,184,930,0⟩,⟨184,185,922,0⟩,⟨185,186,908,0⟩,⟨186,187,900,0⟩,⟨187,188,886,0⟩,⟨188,189,879,0⟩,⟨189,190,865,0⟩,⟨190,191,858,0⟩,⟨191,192,845,0⟩,⟨192,193,838,0⟩,⟨193,194,825,0⟩,⟨194,195,819,0⟩,⟨195,196,806,0⟩,⟨196,197,800,0⟩,⟨197,198,788,0⟩,⟨198,199,782,0⟩,⟨199,200,770,0⟩,⟨200,201,765,0⟩,⟨201,202,753,0⟩,⟨202,203,748,0⟩,⟨203,204,737,0⟩,⟨204,205,731,0⟩,⟨205,206,721,0⟩,⟨206,207,716,0⟩,⟨207,208,705,0⟩,⟨208,209,700,0⟩,⟨209,210,690,0⟩,⟨210,211,685,0⟩,⟨211,212,676,0⟩,⟨212,213,671,0⟩,⟨213,214,661,0⟩,⟨214,215,657,0⟩,⟨215,216,648,0⟩,⟨216,217,643,0⟩,⟨217,218,634,0⟩,⟨218,219,630,0⟩,⟨219,220,621,0⟩,⟨220,221,617,0⟩,⟨221,222,609,0⟩,⟨222,223,605,0⟩,⟨223,224,597,0⟩,⟨224,225,593,0⟩,⟨225,226,585,0⟩,⟨226,227,581,0⟩,⟨227,228,573,0⟩,⟨228,229,570,0⟩,⟨229,230,562,0⟩,⟨230,231,559,0⟩,⟨231,232,551,0⟩,⟨232,233,548,0⟩,⟨233,234,541,0⟩,⟨234,235,537,0⟩,⟨235,236,530,0⟩,⟨236,237,527,0⟩,⟨237,238,520,0⟩,⟨238,239,517,0⟩,⟨239,240,511,0⟩,⟨240,241,508,0⟩,⟨241,242,501,0⟩,⟨242,243,498,0⟩,⟨243,244,492,0⟩,⟨244,245,489,0⟩,⟨245,246,483,0⟩,⟨246,247,480,0⟩,⟨247,248,474,0⟩,⟨248,249,471,0⟩,⟨249,250,466,0⟩,⟨250,251,463,0⟩,⟨251,252,458,0⟩,⟨252,253,455,0⟩,⟨253,254,449,0⟩,⟨254,255,447,0⟩,⟨255,256,442,0⟩,⟨256,257,439,0⟩,⟨257,258,434,0⟩,⟨258,259,431,0⟩,⟨259,260,426,0⟩,⟨260,261,424,0⟩,⟨261,262,419,0⟩,⟨262,263,417,0⟩,⟨263,264,412,0⟩,⟨264,265,410,0⟩,⟨265,266,405,0⟩,⟨266,267,403,0⟩,⟨267,268,398,0⟩,⟨268,269,396,0⟩,⟨269,270,392,0⟩,⟨270,271,389,0⟩,⟨271,272,385,0⟩,⟨272,273,383,0⟩,⟨273,274,379,0⟩,⟨274,275,377,0⟩,⟨275,276,373,0⟩,⟨276,277,371,0⟩,⟨277,278,367,0⟩] :=
  join b101_0_139 b101_139_278

theorem b101_278_279 : Done 2 34 [⟨278,279,365,0⟩] :=
  one (R := 365) r101_2269

theorem b101_279_280 : Done 2 34 [⟨279,280,361,0⟩] :=
  one (R := 361) r101_2270

theorem b101_278_280 : Done 2 34 [⟨278,279,365,0⟩,⟨279,280,361,0⟩] :=
  join b101_278_279 b101_279_280

theorem b101_280_281 : Done 2 34 [⟨280,281,359,0⟩] :=
  one (R := 359) r101_2271

theorem b101_281_282 : Done 2 34 [⟨281,282,355,0⟩] :=
  one (R := 355) r101_2272

theorem b101_280_282 : Done 2 34 [⟨280,281,359,0⟩,⟨281,282,355,0⟩] :=
  join b101_280_281 b101_281_282

theorem b101_278_282 : Done 2 34 [⟨278,279,365,0⟩,⟨279,280,361,0⟩,⟨280,281,359,0⟩,⟨281,282,355,0⟩] :=
  join b101_278_280 b101_280_282

theorem b101_282_283 : Done 2 34 [⟨282,283,353,0⟩] :=
  one (R := 353) r101_2273

theorem b101_283_284 : Done 2 34 [⟨283,284,349,0⟩] :=
  one (R := 349) r101_2274

theorem b101_282_284 : Done 2 34 [⟨282,283,353,0⟩,⟨283,284,349,0⟩] :=
  join b101_282_283 b101_283_284

theorem b101_284_285 : Done 2 34 [⟨284,285,348,0⟩] :=
  one (R := 348) r101_2275

theorem b101_285_286 : Done 2 34 [⟨285,286,344,0⟩] :=
  one (R := 344) r101_2276

theorem b101_284_286 : Done 2 34 [⟨284,285,348,0⟩,⟨285,286,344,0⟩] :=
  join b101_284_285 b101_285_286

theorem b101_282_286 : Done 2 34 [⟨282,283,353,0⟩,⟨283,284,349,0⟩,⟨284,285,348,0⟩,⟨285,286,344,0⟩] :=
  join b101_282_284 b101_284_286

theorem b101_278_286 : Done 2 34 [⟨278,279,365,0⟩,⟨279,280,361,0⟩,⟨280,281,359,0⟩,⟨281,282,355,0⟩,⟨282,283,353,0⟩,⟨283,284,349,0⟩,⟨284,285,348,0⟩,⟨285,286,344,0⟩] :=
  join b101_278_282 b101_282_286

theorem b101_286_287 : Done 2 34 [⟨286,287,342,0⟩] :=
  one (R := 342) r101_2277

theorem b101_287_288 : Done 2 34 [⟨287,288,339,0⟩] :=
  one (R := 339) r101_2278

theorem b101_286_288 : Done 2 34 [⟨286,287,342,0⟩,⟨287,288,339,0⟩] :=
  join b101_286_287 b101_287_288

theorem b101_288_289 : Done 2 34 [⟨288,289,337,0⟩] :=
  one (R := 337) r101_2279

theorem b101_289_290 : Done 2 34 [⟨289,290,333,0⟩] :=
  one (R := 333) r101_2280

theorem b101_288_290 : Done 2 34 [⟨288,289,337,0⟩,⟨289,290,333,0⟩] :=
  join b101_288_289 b101_289_290

theorem b101_286_290 : Done 2 34 [⟨286,287,342,0⟩,⟨287,288,339,0⟩,⟨288,289,337,0⟩,⟨289,290,333,0⟩] :=
  join b101_286_288 b101_288_290

theorem b101_290_291 : Done 2 34 [⟨290,291,332,0⟩] :=
  one (R := 332) r101_2281

theorem b101_291_292 : Done 2 34 [⟨291,292,328,0⟩] :=
  one (R := 328) r101_2282

theorem b101_290_292 : Done 2 34 [⟨290,291,332,0⟩,⟨291,292,328,0⟩] :=
  join b101_290_291 b101_291_292

theorem b101_292_293 : Done 2 34 [⟨292,293,326,0⟩] :=
  one (R := 326) r101_2283

theorem b101_293_294 : Done 2 34 [⟨293,294,323,0⟩] :=
  one (R := 323) r101_2284

theorem b101_294_295 : Done 2 34 [⟨294,295,321,0⟩] :=
  one (R := 321) r101_2285

theorem b101_293_295 : Done 2 34 [⟨293,294,323,0⟩,⟨294,295,321,0⟩] :=
  join b101_293_294 b101_294_295

theorem b101_292_295 : Done 2 34 [⟨292,293,326,0⟩,⟨293,294,323,0⟩,⟨294,295,321,0⟩] :=
  join b101_292_293 b101_293_295

theorem b101_290_295 : Done 2 34 [⟨290,291,332,0⟩,⟨291,292,328,0⟩,⟨292,293,326,0⟩,⟨293,294,323,0⟩,⟨294,295,321,0⟩] :=
  join b101_290_292 b101_292_295

theorem b101_286_295 : Done 2 34 [⟨286,287,342,0⟩,⟨287,288,339,0⟩,⟨288,289,337,0⟩,⟨289,290,333,0⟩,⟨290,291,332,0⟩,⟨291,292,328,0⟩,⟨292,293,326,0⟩,⟨293,294,323,0⟩,⟨294,295,321,0⟩] :=
  join b101_286_290 b101_290_295

theorem b101_278_295 : Done 2 34 [⟨278,279,365,0⟩,⟨279,280,361,0⟩,⟨280,281,359,0⟩,⟨281,282,355,0⟩,⟨282,283,353,0⟩,⟨283,284,349,0⟩,⟨284,285,348,0⟩,⟨285,286,344,0⟩,⟨286,287,342,0⟩,⟨287,288,339,0⟩,⟨288,289,337,0⟩,⟨289,290,333,0⟩,⟨290,291,332,0⟩,⟨291,292,328,0⟩,⟨292,293,326,0⟩,⟨293,294,323,0⟩,⟨294,295,321,0⟩] :=
  join b101_278_286 b101_286_295

theorem b101_295_296 : Done 2 34 [⟨295,296,318,0⟩] :=
  one (R := 318) r101_2286

theorem b101_296_297 : Done 2 34 [⟨296,297,317,0⟩] :=
  one (R := 317) r101_2287

theorem b101_295_297 : Done 2 34 [⟨295,296,318,0⟩,⟨296,297,317,0⟩] :=
  join b101_295_296 b101_296_297

theorem b101_297_298 : Done 2 34 [⟨297,298,313,0⟩] :=
  one (R := 313) r101_2288

theorem b101_298_299 : Done 2 34 [⟨298,299,312,0⟩] :=
  one (R := 312) r101_2289

theorem b101_297_299 : Done 2 34 [⟨297,298,313,0⟩,⟨298,299,312,0⟩] :=
  join b101_297_298 b101_298_299

theorem b101_295_299 : Done 2 34 [⟨295,296,318,0⟩,⟨296,297,317,0⟩,⟨297,298,313,0⟩,⟨298,299,312,0⟩] :=
  join b101_295_297 b101_297_299

theorem b101_299_300 : Done 2 34 [⟨299,300,309,0⟩] :=
  one (R := 309) r101_2290

theorem b101_300_301 : Done 2 34 [⟨300,301,307,0⟩] :=
  one (R := 307) r101_2291

theorem b101_299_301 : Done 2 34 [⟨299,300,309,0⟩,⟨300,301,307,0⟩] :=
  join b101_299_300 b101_300_301

theorem b101_301_302 : Done 2 34 [⟨301,302,304,0⟩] :=
  one (R := 304) r101_2292

theorem b101_302_303 : Done 2 34 [⟨302,303,303,0⟩] :=
  one (R := 303) r101_2293

theorem b101_301_303 : Done 2 34 [⟨301,302,304,0⟩,⟨302,303,303,0⟩] :=
  join b101_301_302 b101_302_303

theorem b101_299_303 : Done 2 34 [⟨299,300,309,0⟩,⟨300,301,307,0⟩,⟨301,302,304,0⟩,⟨302,303,303,0⟩] :=
  join b101_299_301 b101_301_303

theorem b101_295_303 : Done 2 34 [⟨295,296,318,0⟩,⟨296,297,317,0⟩,⟨297,298,313,0⟩,⟨298,299,312,0⟩,⟨299,300,309,0⟩,⟨300,301,307,0⟩,⟨301,302,304,0⟩,⟨302,303,303,0⟩] :=
  join b101_295_299 b101_299_303

theorem b101_303_304 : Done 2 34 [⟨303,304,300,0⟩] :=
  one (R := 300) r101_2294

theorem b101_304_305 : Done 2 34 [⟨304,305,298,0⟩] :=
  one (R := 298) r101_2295

theorem b101_303_305 : Done 2 34 [⟨303,304,300,0⟩,⟨304,305,298,0⟩] :=
  join b101_303_304 b101_304_305

theorem b101_305_306 : Done 2 34 [⟨305,306,295,0⟩] :=
  one (R := 295) r101_2296

theorem b101_306_307 : Done 2 34 [⟨306,307,294,0⟩] :=
  one (R := 294) r101_2297

theorem b101_305_307 : Done 2 34 [⟨305,306,295,0⟩,⟨306,307,294,0⟩] :=
  join b101_305_306 b101_306_307

theorem b101_303_307 : Done 2 34 [⟨303,304,300,0⟩,⟨304,305,298,0⟩,⟨305,306,295,0⟩,⟨306,307,294,0⟩] :=
  join b101_303_305 b101_305_307

theorem b101_307_308 : Done 2 34 [⟨307,308,291,0⟩] :=
  one (R := 291) r101_2298

theorem b101_308_309 : Done 2 34 [⟨308,309,290,0⟩] :=
  one (R := 290) r101_2299

theorem b101_307_309 : Done 2 34 [⟨307,308,291,0⟩,⟨308,309,290,0⟩] :=
  join b101_307_308 b101_308_309

theorem b101_309_310 : Done 2 34 [⟨309,310,287,0⟩] :=
  one (R := 287) r101_2300

theorem b101_310_311 : Done 2 34 [⟨310,311,285,0⟩] :=
  one (R := 285) r101_2301

theorem b101_311_312 : Done 2 34 [⟨311,312,283,0⟩] :=
  one (R := 283) r101_2302

theorem b101_310_312 : Done 2 34 [⟨310,311,285,0⟩,⟨311,312,283,0⟩] :=
  join b101_310_311 b101_311_312

theorem b101_309_312 : Done 2 34 [⟨309,310,287,0⟩,⟨310,311,285,0⟩,⟨311,312,283,0⟩] :=
  join b101_309_310 b101_310_312

theorem b101_307_312 : Done 2 34 [⟨307,308,291,0⟩,⟨308,309,290,0⟩,⟨309,310,287,0⟩,⟨310,311,285,0⟩,⟨311,312,283,0⟩] :=
  join b101_307_309 b101_309_312

theorem b101_303_312 : Done 2 34 [⟨303,304,300,0⟩,⟨304,305,298,0⟩,⟨305,306,295,0⟩,⟨306,307,294,0⟩,⟨307,308,291,0⟩,⟨308,309,290,0⟩,⟨309,310,287,0⟩,⟨310,311,285,0⟩,⟨311,312,283,0⟩] :=
  join b101_303_307 b101_307_312

theorem b101_295_312 : Done 2 34 [⟨295,296,318,0⟩,⟨296,297,317,0⟩,⟨297,298,313,0⟩,⟨298,299,312,0⟩,⟨299,300,309,0⟩,⟨300,301,307,0⟩,⟨301,302,304,0⟩,⟨302,303,303,0⟩,⟨303,304,300,0⟩,⟨304,305,298,0⟩,⟨305,306,295,0⟩,⟨306,307,294,0⟩,⟨307,308,291,0⟩,⟨308,309,290,0⟩,⟨309,310,287,0⟩,⟨310,311,285,0⟩,⟨311,312,283,0⟩] :=
  join b101_295_303 b101_303_312

theorem b101_278_312 : Done 2 34 [⟨278,279,365,0⟩,⟨279,280,361,0⟩,⟨280,281,359,0⟩,⟨281,282,355,0⟩,⟨282,283,353,0⟩,⟨283,284,349,0⟩,⟨284,285,348,0⟩,⟨285,286,344,0⟩,⟨286,287,342,0⟩,⟨287,288,339,0⟩,⟨288,289,337,0⟩,⟨289,290,333,0⟩,⟨290,291,332,0⟩,⟨291,292,328,0⟩,⟨292,293,326,0⟩,⟨293,294,323,0⟩,⟨294,295,321,0⟩,⟨295,296,318,0⟩,⟨296,297,317,0⟩,⟨297,298,313,0⟩,⟨298,299,312,0⟩,⟨299,300,309,0⟩,⟨300,301,307,0⟩,⟨301,302,304,0⟩,⟨302,303,303,0⟩,⟨303,304,300,0⟩,⟨304,305,298,0⟩,⟨305,306,295,0⟩,⟨306,307,294,0⟩,⟨307,308,291,0⟩,⟨308,309,290,0⟩,⟨309,310,287,0⟩,⟨310,311,285,0⟩,⟨311,312,283,0⟩] :=
  join b101_278_295 b101_295_312

theorem b101_312_313 : Done 2 34 [⟨312,313,281,0⟩] :=
  one (R := 281) r101_2303

theorem b101_313_314 : Done 2 34 [⟨313,314,279,0⟩] :=
  one (R := 279) r101_2304

theorem b101_312_314 : Done 2 34 [⟨312,313,281,0⟩,⟨313,314,279,0⟩] :=
  join b101_312_313 b101_313_314

theorem b101_314_315 : Done 2 34 [⟨314,315,277,0⟩] :=
  one (R := 277) r101_2305

theorem b101_315_316 : Done 2 34 [⟨315,316,275,0⟩] :=
  one (R := 275) r101_2306

theorem b101_314_316 : Done 2 34 [⟨314,315,277,0⟩,⟨315,316,275,0⟩] :=
  join b101_314_315 b101_315_316

theorem b101_312_316 : Done 2 34 [⟨312,313,281,0⟩,⟨313,314,279,0⟩,⟨314,315,277,0⟩,⟨315,316,275,0⟩] :=
  join b101_312_314 b101_314_316

theorem b101_316_317 : Done 2 34 [⟨316,317,273,0⟩] :=
  one (R := 273) r101_2307

theorem b101_317_318 : Done 2 34 [⟨317,318,271,0⟩] :=
  one (R := 271) r101_2308

theorem b101_316_318 : Done 2 34 [⟨316,317,273,0⟩,⟨317,318,271,0⟩] :=
  join b101_316_317 b101_317_318

theorem b101_318_319 : Done 2 34 [⟨318,319,269,0⟩] :=
  one (R := 269) r101_2309

theorem b101_319_320 : Done 2 34 [⟨319,320,267,0⟩] :=
  one (R := 267) r101_2310

theorem b101_318_320 : Done 2 34 [⟨318,319,269,0⟩,⟨319,320,267,0⟩] :=
  join b101_318_319 b101_319_320

theorem b101_316_320 : Done 2 34 [⟨316,317,273,0⟩,⟨317,318,271,0⟩,⟨318,319,269,0⟩,⟨319,320,267,0⟩] :=
  join b101_316_318 b101_318_320

theorem b101_312_320 : Done 2 34 [⟨312,313,281,0⟩,⟨313,314,279,0⟩,⟨314,315,277,0⟩,⟨315,316,275,0⟩,⟨316,317,273,0⟩,⟨317,318,271,0⟩,⟨318,319,269,0⟩,⟨319,320,267,0⟩] :=
  join b101_312_316 b101_316_320

theorem b101_320_321 : Done 2 34 [⟨320,321,266,0⟩] :=
  one (R := 266) r101_2311

theorem b101_321_322 : Done 2 34 [⟨321,322,263,0⟩] :=
  one (R := 263) r101_2312

theorem b101_320_322 : Done 2 34 [⟨320,321,266,0⟩,⟨321,322,263,0⟩] :=
  join b101_320_321 b101_321_322

theorem b101_322_323 : Done 2 34 [⟨322,323,262,0⟩] :=
  one (R := 262) r101_2313

theorem b101_323_324 : Done 2 34 [⟨323,324,260,0⟩] :=
  one (R := 260) r101_2314

theorem b101_322_324 : Done 2 34 [⟨322,323,262,0⟩,⟨323,324,260,0⟩] :=
  join b101_322_323 b101_323_324

theorem b101_320_324 : Done 2 34 [⟨320,321,266,0⟩,⟨321,322,263,0⟩,⟨322,323,262,0⟩,⟨323,324,260,0⟩] :=
  join b101_320_322 b101_322_324

theorem b101_324_325 : Done 2 34 [⟨324,325,258,0⟩] :=
  one (R := 258) r101_2315

theorem b101_325_326 : Done 2 34 [⟨325,326,256,0⟩] :=
  one (R := 256) r101_2316

theorem b101_324_326 : Done 2 34 [⟨324,325,258,0⟩,⟨325,326,256,0⟩] :=
  join b101_324_325 b101_325_326

theorem b101_326_327 : Done 2 34 [⟨326,327,255,0⟩] :=
  one (R := 255) r101_2317

theorem b101_327_328 : Done 2 34 [⟨327,328,252,0⟩] :=
  one (R := 252) r101_2318

theorem b101_328_329 : Done 2 34 [⟨328,329,251,0⟩] :=
  one (R := 251) r101_2319

theorem b101_327_329 : Done 2 34 [⟨327,328,252,0⟩,⟨328,329,251,0⟩] :=
  join b101_327_328 b101_328_329

theorem b101_326_329 : Done 2 34 [⟨326,327,255,0⟩,⟨327,328,252,0⟩,⟨328,329,251,0⟩] :=
  join b101_326_327 b101_327_329

theorem b101_324_329 : Done 2 34 [⟨324,325,258,0⟩,⟨325,326,256,0⟩,⟨326,327,255,0⟩,⟨327,328,252,0⟩,⟨328,329,251,0⟩] :=
  join b101_324_326 b101_326_329

theorem b101_320_329 : Done 2 34 [⟨320,321,266,0⟩,⟨321,322,263,0⟩,⟨322,323,262,0⟩,⟨323,324,260,0⟩,⟨324,325,258,0⟩,⟨325,326,256,0⟩,⟨326,327,255,0⟩,⟨327,328,252,0⟩,⟨328,329,251,0⟩] :=
  join b101_320_324 b101_324_329

theorem b101_312_329 : Done 2 34 [⟨312,313,281,0⟩,⟨313,314,279,0⟩,⟨314,315,277,0⟩,⟨315,316,275,0⟩,⟨316,317,273,0⟩,⟨317,318,271,0⟩,⟨318,319,269,0⟩,⟨319,320,267,0⟩,⟨320,321,266,0⟩,⟨321,322,263,0⟩,⟨322,323,262,0⟩,⟨323,324,260,0⟩,⟨324,325,258,0⟩,⟨325,326,256,0⟩,⟨326,327,255,0⟩,⟨327,328,252,0⟩,⟨328,329,251,0⟩] :=
  join b101_312_320 b101_320_329

theorem b101_329_330 : Done 2 34 [⟨329,330,249,0⟩] :=
  one (R := 249) r101_2320

theorem b101_330_331 : Done 2 34 [⟨330,331,248,0⟩] :=
  one (R := 248) r101_2321

theorem b101_329_331 : Done 2 34 [⟨329,330,249,0⟩,⟨330,331,248,0⟩] :=
  join b101_329_330 b101_330_331

theorem b101_331_332 : Done 2 34 [⟨331,332,246,0⟩] :=
  one (R := 246) r101_2322

theorem b101_332_333 : Done 2 34 [⟨332,333,245,0⟩] :=
  one (R := 245) r101_2323

theorem b101_331_333 : Done 2 34 [⟨331,332,246,0⟩,⟨332,333,245,0⟩] :=
  join b101_331_332 b101_332_333

theorem b101_329_333 : Done 2 34 [⟨329,330,249,0⟩,⟨330,331,248,0⟩,⟨331,332,246,0⟩,⟨332,333,245,0⟩] :=
  join b101_329_331 b101_331_333

theorem b101_333_334 : Done 2 34 [⟨333,334,242,0⟩] :=
  one (R := 242) r101_2324

theorem b101_334_335 : Done 2 34 [⟨334,335,241,0⟩] :=
  one (R := 241) r101_2325

theorem b101_333_335 : Done 2 34 [⟨333,334,242,0⟩,⟨334,335,241,0⟩] :=
  join b101_333_334 b101_334_335

theorem b101_335_336 : Done 2 34 [⟨335,336,239,0⟩] :=
  one (R := 239) r101_2326

theorem b101_336_337 : Done 2 34 [⟨336,337,238,0⟩] :=
  one (R := 238) r101_2327

theorem b101_337_338 : Done 2 34 [⟨337,338,236,0⟩] :=
  one (R := 236) r101_2328

theorem b101_336_338 : Done 2 34 [⟨336,337,238,0⟩,⟨337,338,236,0⟩] :=
  join b101_336_337 b101_337_338

theorem b101_335_338 : Done 2 34 [⟨335,336,239,0⟩,⟨336,337,238,0⟩,⟨337,338,236,0⟩] :=
  join b101_335_336 b101_336_338

theorem b101_333_338 : Done 2 34 [⟨333,334,242,0⟩,⟨334,335,241,0⟩,⟨335,336,239,0⟩,⟨336,337,238,0⟩,⟨337,338,236,0⟩] :=
  join b101_333_335 b101_335_338

theorem b101_329_338 : Done 2 34 [⟨329,330,249,0⟩,⟨330,331,248,0⟩,⟨331,332,246,0⟩,⟨332,333,245,0⟩,⟨333,334,242,0⟩,⟨334,335,241,0⟩,⟨335,336,239,0⟩,⟨336,337,238,0⟩,⟨337,338,236,0⟩] :=
  join b101_329_333 b101_333_338

theorem b101_338_339 : Done 2 34 [⟨338,339,235,0⟩] :=
  one (R := 235) r101_2329

theorem b101_339_340 : Done 2 34 [⟨339,340,233,0⟩] :=
  one (R := 233) r101_2330

theorem b101_338_340 : Done 2 34 [⟨338,339,235,0⟩,⟨339,340,233,0⟩] :=
  join b101_338_339 b101_339_340

theorem b101_340_341 : Done 2 34 [⟨340,341,232,0⟩] :=
  one (R := 232) r101_2331

theorem b101_341_342 : Done 2 34 [⟨341,342,230,0⟩] :=
  one (R := 230) r101_2332

theorem b101_340_342 : Done 2 34 [⟨340,341,232,0⟩,⟨341,342,230,0⟩] :=
  join b101_340_341 b101_341_342

theorem b101_338_342 : Done 2 34 [⟨338,339,235,0⟩,⟨339,340,233,0⟩,⟨340,341,232,0⟩,⟨341,342,230,0⟩] :=
  join b101_338_340 b101_340_342

theorem b101_342_343 : Done 2 34 [⟨342,343,229,0⟩] :=
  one (R := 229) r101_2333

theorem b101_343_344 : Done 2 34 [⟨343,344,227,0⟩] :=
  one (R := 227) r101_2334

theorem b101_342_344 : Done 2 34 [⟨342,343,229,0⟩,⟨343,344,227,0⟩] :=
  join b101_342_343 b101_343_344

theorem b101_344_345 : Done 2 34 [⟨344,345,226,0⟩] :=
  one (R := 226) r101_2335

theorem b101_345_346 : Done 2 34 [⟨345,346,224,0⟩] :=
  one (R := 224) r101_2336

theorem b101_346_347 : Done 2 34 [⟨346,347,223,0⟩] :=
  one (R := 223) r101_2337

theorem b101_345_347 : Done 2 34 [⟨345,346,224,0⟩,⟨346,347,223,0⟩] :=
  join b101_345_346 b101_346_347

theorem b101_344_347 : Done 2 34 [⟨344,345,226,0⟩,⟨345,346,224,0⟩,⟨346,347,223,0⟩] :=
  join b101_344_345 b101_345_347

theorem b101_342_347 : Done 2 34 [⟨342,343,229,0⟩,⟨343,344,227,0⟩,⟨344,345,226,0⟩,⟨345,346,224,0⟩,⟨346,347,223,0⟩] :=
  join b101_342_344 b101_344_347

theorem b101_338_347 : Done 2 34 [⟨338,339,235,0⟩,⟨339,340,233,0⟩,⟨340,341,232,0⟩,⟨341,342,230,0⟩,⟨342,343,229,0⟩,⟨343,344,227,0⟩,⟨344,345,226,0⟩,⟨345,346,224,0⟩,⟨346,347,223,0⟩] :=
  join b101_338_342 b101_342_347

theorem b101_329_347 : Done 2 34 [⟨329,330,249,0⟩,⟨330,331,248,0⟩,⟨331,332,246,0⟩,⟨332,333,245,0⟩,⟨333,334,242,0⟩,⟨334,335,241,0⟩,⟨335,336,239,0⟩,⟨336,337,238,0⟩,⟨337,338,236,0⟩,⟨338,339,235,0⟩,⟨339,340,233,0⟩,⟨340,341,232,0⟩,⟨341,342,230,0⟩,⟨342,343,229,0⟩,⟨343,344,227,0⟩,⟨344,345,226,0⟩,⟨345,346,224,0⟩,⟨346,347,223,0⟩] :=
  join b101_329_338 b101_338_347

theorem b101_312_347 : Done 2 34 [⟨312,313,281,0⟩,⟨313,314,279,0⟩,⟨314,315,277,0⟩,⟨315,316,275,0⟩,⟨316,317,273,0⟩,⟨317,318,271,0⟩,⟨318,319,269,0⟩,⟨319,320,267,0⟩,⟨320,321,266,0⟩,⟨321,322,263,0⟩,⟨322,323,262,0⟩,⟨323,324,260,0⟩,⟨324,325,258,0⟩,⟨325,326,256,0⟩,⟨326,327,255,0⟩,⟨327,328,252,0⟩,⟨328,329,251,0⟩,⟨329,330,249,0⟩,⟨330,331,248,0⟩,⟨331,332,246,0⟩,⟨332,333,245,0⟩,⟨333,334,242,0⟩,⟨334,335,241,0⟩,⟨335,336,239,0⟩,⟨336,337,238,0⟩,⟨337,338,236,0⟩,⟨338,339,235,0⟩,⟨339,340,233,0⟩,⟨340,341,232,0⟩,⟨341,342,230,0⟩,⟨342,343,229,0⟩,⟨343,344,227,0⟩,⟨344,345,226,0⟩,⟨345,346,224,0⟩,⟨346,347,223,0⟩] :=
  join b101_312_329 b101_329_347

theorem b101_278_347 : Done 2 34 [⟨278,279,365,0⟩,⟨279,280,361,0⟩,⟨280,281,359,0⟩,⟨281,282,355,0⟩,⟨282,283,353,0⟩,⟨283,284,349,0⟩,⟨284,285,348,0⟩,⟨285,286,344,0⟩,⟨286,287,342,0⟩,⟨287,288,339,0⟩,⟨288,289,337,0⟩,⟨289,290,333,0⟩,⟨290,291,332,0⟩,⟨291,292,328,0⟩,⟨292,293,326,0⟩,⟨293,294,323,0⟩,⟨294,295,321,0⟩,⟨295,296,318,0⟩,⟨296,297,317,0⟩,⟨297,298,313,0⟩,⟨298,299,312,0⟩,⟨299,300,309,0⟩,⟨300,301,307,0⟩,⟨301,302,304,0⟩,⟨302,303,303,0⟩,⟨303,304,300,0⟩,⟨304,305,298,0⟩,⟨305,306,295,0⟩,⟨306,307,294,0⟩,⟨307,308,291,0⟩,⟨308,309,290,0⟩,⟨309,310,287,0⟩,⟨310,311,285,0⟩,⟨311,312,283,0⟩,⟨312,313,281,0⟩,⟨313,314,279,0⟩,⟨314,315,277,0⟩,⟨315,316,275,0⟩,⟨316,317,273,0⟩,⟨317,318,271,0⟩,⟨318,319,269,0⟩,⟨319,320,267,0⟩,⟨320,321,266,0⟩,⟨321,322,263,0⟩,⟨322,323,262,0⟩,⟨323,324,260,0⟩,⟨324,325,258,0⟩,⟨325,326,256,0⟩,⟨326,327,255,0⟩,⟨327,328,252,0⟩,⟨328,329,251,0⟩,⟨329,330,249,0⟩,⟨330,331,248,0⟩,⟨331,332,246,0⟩,⟨332,333,245,0⟩,⟨333,334,242,0⟩,⟨334,335,241,0⟩,⟨335,336,239,0⟩,⟨336,337,238,0⟩,⟨337,338,236,0⟩,⟨338,339,235,0⟩,⟨339,340,233,0⟩,⟨340,341,232,0⟩,⟨341,342,230,0⟩,⟨342,343,229,0⟩,⟨343,344,227,0⟩,⟨344,345,226,0⟩,⟨345,346,224,0⟩,⟨346,347,223,0⟩] :=
  join b101_278_312 b101_312_347

theorem b101_347_348 : Done 2 34 [⟨347,348,221,0⟩] :=
  one (R := 221) r101_2338

theorem b101_348_349 : Done 2 34 [⟨348,349,220,0⟩] :=
  one (R := 220) r101_2339

theorem b101_347_349 : Done 2 34 [⟨347,348,221,0⟩,⟨348,349,220,0⟩] :=
  join b101_347_348 b101_348_349

theorem b101_349_350 : Done 2 34 [⟨349,350,218,0⟩] :=
  one (R := 218) r101_2340

theorem b101_350_351 : Done 2 34 [⟨350,351,217,0⟩] :=
  one (R := 217) r101_2341

theorem b101_349_351 : Done 2 34 [⟨349,350,218,0⟩,⟨350,351,217,0⟩] :=
  join b101_349_350 b101_350_351

theorem b101_347_351 : Done 2 34 [⟨347,348,221,0⟩,⟨348,349,220,0⟩,⟨349,350,218,0⟩,⟨350,351,217,0⟩] :=
  join b101_347_349 b101_349_351

theorem b101_351_352 : Done 2 34 [⟨351,352,215,0⟩] :=
  one (R := 215) r101_2342

theorem b101_352_353 : Done 2 34 [⟨352,353,214,0⟩] :=
  one (R := 214) r101_2343

theorem b101_351_353 : Done 2 34 [⟨351,352,215,0⟩,⟨352,353,214,0⟩] :=
  join b101_351_352 b101_352_353

theorem b101_353_354 : Done 2 34 [⟨353,354,213,0⟩] :=
  one (R := 213) r101_2344

theorem b101_354_355 : Done 2 34 [⟨354,355,212,0⟩] :=
  one (R := 212) r101_2345

theorem b101_353_355 : Done 2 34 [⟨353,354,213,0⟩,⟨354,355,212,0⟩] :=
  join b101_353_354 b101_354_355

theorem b101_351_355 : Done 2 34 [⟨351,352,215,0⟩,⟨352,353,214,0⟩,⟨353,354,213,0⟩,⟨354,355,212,0⟩] :=
  join b101_351_353 b101_353_355

theorem b101_347_355 : Done 2 34 [⟨347,348,221,0⟩,⟨348,349,220,0⟩,⟨349,350,218,0⟩,⟨350,351,217,0⟩,⟨351,352,215,0⟩,⟨352,353,214,0⟩,⟨353,354,213,0⟩,⟨354,355,212,0⟩] :=
  join b101_347_351 b101_351_355

theorem b101_355_356 : Done 2 34 [⟨355,356,210,0⟩] :=
  one (R := 210) r101_2346

theorem b101_356_357 : Done 2 34 [⟨356,357,209,0⟩] :=
  one (R := 209) r101_2347

theorem b101_355_357 : Done 2 34 [⟨355,356,210,0⟩,⟨356,357,209,0⟩] :=
  join b101_355_356 b101_356_357

theorem b101_357_358 : Done 2 34 [⟨357,358,207,0⟩] :=
  one (R := 207) r101_2348

theorem b101_358_359 : Done 2 34 [⟨358,359,206,0⟩] :=
  one (R := 206) r101_2349

theorem b101_357_359 : Done 2 34 [⟨357,358,207,0⟩,⟨358,359,206,0⟩] :=
  join b101_357_358 b101_358_359

theorem b101_355_359 : Done 2 34 [⟨355,356,210,0⟩,⟨356,357,209,0⟩,⟨357,358,207,0⟩,⟨358,359,206,0⟩] :=
  join b101_355_357 b101_357_359

theorem b101_359_360 : Done 2 34 [⟨359,360,205,0⟩] :=
  one (R := 205) r101_2350

theorem b101_360_361 : Done 2 34 [⟨360,361,204,0⟩] :=
  one (R := 204) r101_2351

theorem b101_359_361 : Done 2 34 [⟨359,360,205,0⟩,⟨360,361,204,0⟩] :=
  join b101_359_360 b101_360_361

theorem b101_361_362 : Done 2 34 [⟨361,362,202,0⟩] :=
  one (R := 202) r101_2352

theorem b101_362_363 : Done 2 34 [⟨362,363,201,0⟩] :=
  one (R := 201) r101_2353

theorem b101_363_364 : Done 2 34 [⟨363,364,200,0⟩] :=
  one (R := 200) r101_2354

theorem b101_362_364 : Done 2 34 [⟨362,363,201,0⟩,⟨363,364,200,0⟩] :=
  join b101_362_363 b101_363_364

theorem b101_361_364 : Done 2 34 [⟨361,362,202,0⟩,⟨362,363,201,0⟩,⟨363,364,200,0⟩] :=
  join b101_361_362 b101_362_364

theorem b101_359_364 : Done 2 34 [⟨359,360,205,0⟩,⟨360,361,204,0⟩,⟨361,362,202,0⟩,⟨362,363,201,0⟩,⟨363,364,200,0⟩] :=
  join b101_359_361 b101_361_364

theorem b101_355_364 : Done 2 34 [⟨355,356,210,0⟩,⟨356,357,209,0⟩,⟨357,358,207,0⟩,⟨358,359,206,0⟩,⟨359,360,205,0⟩,⟨360,361,204,0⟩,⟨361,362,202,0⟩,⟨362,363,201,0⟩,⟨363,364,200,0⟩] :=
  join b101_355_359 b101_359_364

theorem b101_347_364 : Done 2 34 [⟨347,348,221,0⟩,⟨348,349,220,0⟩,⟨349,350,218,0⟩,⟨350,351,217,0⟩,⟨351,352,215,0⟩,⟨352,353,214,0⟩,⟨353,354,213,0⟩,⟨354,355,212,0⟩,⟨355,356,210,0⟩,⟨356,357,209,0⟩,⟨357,358,207,0⟩,⟨358,359,206,0⟩,⟨359,360,205,0⟩,⟨360,361,204,0⟩,⟨361,362,202,0⟩,⟨362,363,201,0⟩,⟨363,364,200,0⟩] :=
  join b101_347_355 b101_355_364

theorem b101_364_365 : Done 2 34 [⟨364,365,199,0⟩] :=
  one (R := 199) r101_2355

theorem b101_365_366 : Done 2 34 [⟨365,366,197,0⟩] :=
  one (R := 197) r101_2356

theorem b101_364_366 : Done 2 34 [⟨364,365,199,0⟩,⟨365,366,197,0⟩] :=
  join b101_364_365 b101_365_366

theorem b101_366_367 : Done 2 34 [⟨366,367,196,0⟩] :=
  one (R := 196) r101_2357

theorem b101_367_368 : Done 2 34 [⟨367,368,195,0⟩] :=
  one (R := 195) r101_2358

theorem b101_366_368 : Done 2 34 [⟨366,367,196,0⟩,⟨367,368,195,0⟩] :=
  join b101_366_367 b101_367_368

theorem b101_364_368 : Done 2 34 [⟨364,365,199,0⟩,⟨365,366,197,0⟩,⟨366,367,196,0⟩,⟨367,368,195,0⟩] :=
  join b101_364_366 b101_366_368

theorem b101_368_369 : Done 2 34 [⟨368,369,194,0⟩] :=
  one (R := 194) r101_2359

theorem b101_369_370 : Done 2 34 [⟨369,371,192,0⟩] :=
  one (R := 192) r101_2360

theorem b101_368_370 : Done 2 34 [⟨368,369,194,0⟩,⟨369,371,192,0⟩] :=
  join b101_368_369 b101_369_370

theorem b101_370_371 : Done 2 34 [⟨371,372,190,0⟩] :=
  one (R := 190) r101_2361

theorem b101_371_372 : Done 2 34 [⟨372,373,189,0⟩] :=
  one (R := 189) r101_2362

theorem b101_372_373 : Done 2 34 [⟨373,374,188,0⟩] :=
  one (R := 188) r101_2363

theorem b101_371_373 : Done 2 34 [⟨372,373,189,0⟩,⟨373,374,188,0⟩] :=
  join b101_371_372 b101_372_373

theorem b101_370_373 : Done 2 34 [⟨371,372,190,0⟩,⟨372,373,189,0⟩,⟨373,374,188,0⟩] :=
  join b101_370_371 b101_371_373

theorem b101_368_373 : Done 2 34 [⟨368,369,194,0⟩,⟨369,371,192,0⟩,⟨371,372,190,0⟩,⟨372,373,189,0⟩,⟨373,374,188,0⟩] :=
  join b101_368_370 b101_370_373

theorem b101_364_373 : Done 2 34 [⟨364,365,199,0⟩,⟨365,366,197,0⟩,⟨366,367,196,0⟩,⟨367,368,195,0⟩,⟨368,369,194,0⟩,⟨369,371,192,0⟩,⟨371,372,190,0⟩,⟨372,373,189,0⟩,⟨373,374,188,0⟩] :=
  join b101_364_368 b101_368_373

theorem b101_373_374 : Done 2 34 [⟨374,375,187,0⟩] :=
  one (R := 187) r101_2364

theorem b101_374_375 : Done 2 34 [⟨375,377,185,0⟩] :=
  one (R := 185) r101_2365

theorem b101_373_375 : Done 2 34 [⟨374,375,187,0⟩,⟨375,377,185,0⟩] :=
  join b101_373_374 b101_374_375

theorem b101_375_376 : Done 2 34 [⟨377,379,183,0⟩] :=
  one (R := 183) r101_2366

theorem b101_376_377 : Done 2 34 [⟨379,380,181,0⟩] :=
  one (R := 181) r101_2367

theorem b101_375_377 : Done 2 34 [⟨377,379,183,0⟩,⟨379,380,181,0⟩] :=
  join b101_375_376 b101_376_377

theorem b101_373_377 : Done 2 34 [⟨374,375,187,0⟩,⟨375,377,185,0⟩,⟨377,379,183,0⟩,⟨379,380,181,0⟩] :=
  join b101_373_375 b101_375_377

theorem b101_377_378 : Done 2 34 [⟨380,381,180,0⟩] :=
  one (R := 180) r101_2368

theorem b101_378_379 : Done 2 34 [⟨381,382,179,0⟩] :=
  one (R := 179) r101_2369

theorem b101_377_379 : Done 2 34 [⟨380,381,180,0⟩,⟨381,382,179,0⟩] :=
  join b101_377_378 b101_378_379

theorem b101_379_380 : Done 2 34 [⟨382,383,178,0⟩] :=
  one (R := 178) r101_2370

theorem b101_380_381 : Done 2 34 [⟨383,384,177,0⟩] :=
  one (R := 177) r101_2371

theorem b101_381_382 : Done 2 34 [⟨384,385,176,0⟩] :=
  one (R := 176) r101_2372

theorem b101_380_382 : Done 2 34 [⟨383,384,177,0⟩,⟨384,385,176,0⟩] :=
  join b101_380_381 b101_381_382

theorem b101_379_382 : Done 2 34 [⟨382,383,178,0⟩,⟨383,384,177,0⟩,⟨384,385,176,0⟩] :=
  join b101_379_380 b101_380_382

theorem b101_377_382 : Done 2 34 [⟨380,381,180,0⟩,⟨381,382,179,0⟩,⟨382,383,178,0⟩,⟨383,384,177,0⟩,⟨384,385,176,0⟩] :=
  join b101_377_379 b101_379_382

theorem b101_373_382 : Done 2 34 [⟨374,375,187,0⟩,⟨375,377,185,0⟩,⟨377,379,183,0⟩,⟨379,380,181,0⟩,⟨380,381,180,0⟩,⟨381,382,179,0⟩,⟨382,383,178,0⟩,⟨383,384,177,0⟩,⟨384,385,176,0⟩] :=
  join b101_373_377 b101_377_382

theorem b101_364_382 : Done 2 34 [⟨364,365,199,0⟩,⟨365,366,197,0⟩,⟨366,367,196,0⟩,⟨367,368,195,0⟩,⟨368,369,194,0⟩,⟨369,371,192,0⟩,⟨371,372,190,0⟩,⟨372,373,189,0⟩,⟨373,374,188,0⟩,⟨374,375,187,0⟩,⟨375,377,185,0⟩,⟨377,379,183,0⟩,⟨379,380,181,0⟩,⟨380,381,180,0⟩,⟨381,382,179,0⟩,⟨382,383,178,0⟩,⟨383,384,177,0⟩,⟨384,385,176,0⟩] :=
  join b101_364_373 b101_373_382

theorem b101_347_382 : Done 2 34 [⟨347,348,221,0⟩,⟨348,349,220,0⟩,⟨349,350,218,0⟩,⟨350,351,217,0⟩,⟨351,352,215,0⟩,⟨352,353,214,0⟩,⟨353,354,213,0⟩,⟨354,355,212,0⟩,⟨355,356,210,0⟩,⟨356,357,209,0⟩,⟨357,358,207,0⟩,⟨358,359,206,0⟩,⟨359,360,205,0⟩,⟨360,361,204,0⟩,⟨361,362,202,0⟩,⟨362,363,201,0⟩,⟨363,364,200,0⟩,⟨364,365,199,0⟩,⟨365,366,197,0⟩,⟨366,367,196,0⟩,⟨367,368,195,0⟩,⟨368,369,194,0⟩,⟨369,371,192,0⟩,⟨371,372,190,0⟩,⟨372,373,189,0⟩,⟨373,374,188,0⟩,⟨374,375,187,0⟩,⟨375,377,185,0⟩,⟨377,379,183,0⟩,⟨379,380,181,0⟩,⟨380,381,180,0⟩,⟨381,382,179,0⟩,⟨382,383,178,0⟩,⟨383,384,177,0⟩,⟨384,385,176,0⟩] :=
  join b101_347_364 b101_364_382

theorem b101_382_383 : Done 2 34 [⟨385,386,175,0⟩] :=
  one (R := 175) r101_2373

theorem b101_383_384 : Done 2 34 [⟨386,387,174,0⟩] :=
  one (R := 174) r101_2374

theorem b101_382_384 : Done 2 34 [⟨385,386,175,0⟩,⟨386,387,174,0⟩] :=
  join b101_382_383 b101_383_384

theorem b101_384_385 : Done 2 34 [⟨387,388,173,0⟩] :=
  one (R := 173) r101_2375

theorem b101_385_386 : Done 2 34 [⟨388,389,172,0⟩] :=
  one (R := 172) r101_2376

theorem b101_384_386 : Done 2 34 [⟨387,388,173,0⟩,⟨388,389,172,0⟩] :=
  join b101_384_385 b101_385_386

theorem b101_382_386 : Done 2 34 [⟨385,386,175,0⟩,⟨386,387,174,0⟩,⟨387,388,173,0⟩,⟨388,389,172,0⟩] :=
  join b101_382_384 b101_384_386

theorem b101_386_387 : Done 2 34 [⟨389,390,171,0⟩] :=
  one (R := 171) r101_2377

theorem b101_387_388 : Done 2 34 [⟨390,391,170,0⟩] :=
  one (R := 170) r101_2378

theorem b101_386_388 : Done 2 34 [⟨389,390,171,0⟩,⟨390,391,170,0⟩] :=
  join b101_386_387 b101_387_388

theorem b101_388_389 : Done 2 34 [⟨391,392,169,0⟩] :=
  one (R := 169) r101_2379

theorem b101_389_390 : Done 2 34 [⟨392,393,168,0⟩] :=
  one (R := 168) r101_2380

theorem b101_388_390 : Done 2 34 [⟨391,392,169,0⟩,⟨392,393,168,0⟩] :=
  join b101_388_389 b101_389_390

theorem b101_386_390 : Done 2 34 [⟨389,390,171,0⟩,⟨390,391,170,0⟩,⟨391,392,169,0⟩,⟨392,393,168,0⟩] :=
  join b101_386_388 b101_388_390

theorem b101_382_390 : Done 2 34 [⟨385,386,175,0⟩,⟨386,387,174,0⟩,⟨387,388,173,0⟩,⟨388,389,172,0⟩,⟨389,390,171,0⟩,⟨390,391,170,0⟩,⟨391,392,169,0⟩,⟨392,393,168,0⟩] :=
  join b101_382_386 b101_386_390

theorem b101_390_391 : Done 2 34 [⟨393,394,167,0⟩] :=
  one (R := 167) r101_2381

theorem b101_391_392 : Done 2 34 [⟨394,395,166,0⟩] :=
  one (R := 166) r101_2382

theorem b101_390_392 : Done 2 34 [⟨393,394,167,0⟩,⟨394,395,166,0⟩] :=
  join b101_390_391 b101_391_392

theorem b101_392_393 : Done 2 34 [⟨395,396,165,0⟩] :=
  one (R := 165) r101_2383

theorem b101_393_394 : Done 2 34 [⟨396,397,164,0⟩] :=
  one (R := 164) r101_2384

theorem b101_392_394 : Done 2 34 [⟨395,396,165,0⟩,⟨396,397,164,0⟩] :=
  join b101_392_393 b101_393_394

theorem b101_390_394 : Done 2 34 [⟨393,394,167,0⟩,⟨394,395,166,0⟩,⟨395,396,165,0⟩,⟨396,397,164,0⟩] :=
  join b101_390_392 b101_392_394

theorem b101_394_395 : Done 2 34 [⟨397,398,163,0⟩] :=
  one (R := 163) r101_2385

theorem b101_395_396 : Done 2 34 [⟨398,399,162,0⟩] :=
  one (R := 162) r101_2386

theorem b101_394_396 : Done 2 34 [⟨397,398,163,0⟩,⟨398,399,162,0⟩] :=
  join b101_394_395 b101_395_396

theorem b101_396_397 : Done 2 34 [⟨399,401,161,0⟩] :=
  one (R := 161) r101_2387

theorem b101_397_398 : Done 2 34 [⟨401,403,159,0⟩] :=
  one (R := 159) r101_2388

theorem b101_398_399 : Done 2 34 [⟨403,404,158,0⟩] :=
  one (R := 158) r101_2389

theorem b101_397_399 : Done 2 34 [⟨401,403,159,0⟩,⟨403,404,158,0⟩] :=
  join b101_397_398 b101_398_399

theorem b101_396_399 : Done 2 34 [⟨399,401,161,0⟩,⟨401,403,159,0⟩,⟨403,404,158,0⟩] :=
  join b101_396_397 b101_397_399

theorem b101_394_399 : Done 2 34 [⟨397,398,163,0⟩,⟨398,399,162,0⟩,⟨399,401,161,0⟩,⟨401,403,159,0⟩,⟨403,404,158,0⟩] :=
  join b101_394_396 b101_396_399

theorem b101_390_399 : Done 2 34 [⟨393,394,167,0⟩,⟨394,395,166,0⟩,⟨395,396,165,0⟩,⟨396,397,164,0⟩,⟨397,398,163,0⟩,⟨398,399,162,0⟩,⟨399,401,161,0⟩,⟨401,403,159,0⟩,⟨403,404,158,0⟩] :=
  join b101_390_394 b101_394_399

theorem b101_382_399 : Done 2 34 [⟨385,386,175,0⟩,⟨386,387,174,0⟩,⟨387,388,173,0⟩,⟨388,389,172,0⟩,⟨389,390,171,0⟩,⟨390,391,170,0⟩,⟨391,392,169,0⟩,⟨392,393,168,0⟩,⟨393,394,167,0⟩,⟨394,395,166,0⟩,⟨395,396,165,0⟩,⟨396,397,164,0⟩,⟨397,398,163,0⟩,⟨398,399,162,0⟩,⟨399,401,161,0⟩,⟨401,403,159,0⟩,⟨403,404,158,0⟩] :=
  join b101_382_390 b101_390_399

theorem b101_399_400 : Done 2 34 [⟨404,405,157,0⟩] :=
  one (R := 157) r101_2390

theorem b101_400_401 : Done 2 34 [⟨405,406,156,0⟩] :=
  one (R := 156) r101_2391

theorem b101_399_401 : Done 2 34 [⟨404,405,157,0⟩,⟨405,406,156,0⟩] :=
  join b101_399_400 b101_400_401

theorem b101_401_402 : Done 2 34 [⟨406,407,155,0⟩] :=
  one (R := 155) r101_2392

theorem b101_402_403 : Done 2 34 [⟨407,409,154,0⟩] :=
  one (R := 154) r101_2393

theorem b101_401_403 : Done 2 34 [⟨406,407,155,0⟩,⟨407,409,154,0⟩] :=
  join b101_401_402 b101_402_403

theorem b101_399_403 : Done 2 34 [⟨404,405,157,0⟩,⟨405,406,156,0⟩,⟨406,407,155,0⟩,⟨407,409,154,0⟩] :=
  join b101_399_401 b101_401_403

theorem b101_403_404 : Done 2 34 [⟨409,410,153,0⟩] :=
  one (R := 153) r101_2394

theorem b101_404_405 : Done 2 34 [⟨410,411,152,0⟩] :=
  one (R := 152) r101_2395

theorem b101_403_405 : Done 2 34 [⟨409,410,153,0⟩,⟨410,411,152,0⟩] :=
  join b101_403_404 b101_404_405

theorem b101_405_406 : Done 2 34 [⟨411,412,151,0⟩] :=
  one (R := 151) r101_2396

theorem b101_406_407 : Done 2 34 [⟨412,413,150,0⟩] :=
  one (R := 150) r101_2397

theorem b101_407_408 : Done 2 34 [⟨413,415,149,0⟩] :=
  one (R := 149) r101_2398

theorem b101_406_408 : Done 2 34 [⟨412,413,150,0⟩,⟨413,415,149,0⟩] :=
  join b101_406_407 b101_407_408

theorem b101_405_408 : Done 2 34 [⟨411,412,151,0⟩,⟨412,413,150,0⟩,⟨413,415,149,0⟩] :=
  join b101_405_406 b101_406_408

theorem b101_403_408 : Done 2 34 [⟨409,410,153,0⟩,⟨410,411,152,0⟩,⟨411,412,151,0⟩,⟨412,413,150,0⟩,⟨413,415,149,0⟩] :=
  join b101_403_405 b101_405_408

theorem b101_399_408 : Done 2 34 [⟨404,405,157,0⟩,⟨405,406,156,0⟩,⟨406,407,155,0⟩,⟨407,409,154,0⟩,⟨409,410,153,0⟩,⟨410,411,152,0⟩,⟨411,412,151,0⟩,⟨412,413,150,0⟩,⟨413,415,149,0⟩] :=
  join b101_399_403 b101_403_408

theorem b101_408_409 : Done 2 34 [⟨415,416,148,0⟩] :=
  one (R := 148) r101_2399

theorem b101_409_410 : Done 2 34 [⟨416,417,147,0⟩] :=
  one (R := 147) r101_2400

theorem b101_408_410 : Done 2 34 [⟨415,416,148,0⟩,⟨416,417,147,0⟩] :=
  join b101_408_409 b101_409_410

theorem b101_410_411 : Done 2 34 [⟨417,418,146,0⟩] :=
  one (R := 146) r101_2401

theorem b101_411_412 : Done 2 34 [⟨418,419,145,0⟩] :=
  one (R := 145) r101_2402

theorem b101_410_412 : Done 2 34 [⟨417,418,146,0⟩,⟨418,419,145,0⟩] :=
  join b101_410_411 b101_411_412

theorem b101_408_412 : Done 2 34 [⟨415,416,148,0⟩,⟨416,417,147,0⟩,⟨417,418,146,0⟩,⟨418,419,145,0⟩] :=
  join b101_408_410 b101_410_412

theorem b101_412_413 : Done 2 34 [⟨419,421,144,0⟩] :=
  one (R := 144) r101_2403

theorem b101_413_414 : Done 2 34 [⟨421,422,143,0⟩] :=
  one (R := 143) r101_2404

theorem b101_412_414 : Done 2 34 [⟨419,421,144,0⟩,⟨421,422,143,0⟩] :=
  join b101_412_413 b101_413_414

theorem b101_414_415 : Done 2 34 [⟨422,423,142,0⟩] :=
  one (R := 142) r101_2405

theorem b101_415_416 : Done 2 34 [⟨423,425,141,0⟩] :=
  one (R := 141) r101_2406

theorem b101_416_417 : Done 2 34 [⟨425,426,140,0⟩] :=
  one (R := 140) r101_2407

theorem b101_415_417 : Done 2 34 [⟨423,425,141,0⟩,⟨425,426,140,0⟩] :=
  join b101_415_416 b101_416_417

theorem b101_414_417 : Done 2 34 [⟨422,423,142,0⟩,⟨423,425,141,0⟩,⟨425,426,140,0⟩] :=
  join b101_414_415 b101_415_417

theorem b101_412_417 : Done 2 34 [⟨419,421,144,0⟩,⟨421,422,143,0⟩,⟨422,423,142,0⟩,⟨423,425,141,0⟩,⟨425,426,140,0⟩] :=
  join b101_412_414 b101_414_417

theorem b101_408_417 : Done 2 34 [⟨415,416,148,0⟩,⟨416,417,147,0⟩,⟨417,418,146,0⟩,⟨418,419,145,0⟩,⟨419,421,144,0⟩,⟨421,422,143,0⟩,⟨422,423,142,0⟩,⟨423,425,141,0⟩,⟨425,426,140,0⟩] :=
  join b101_408_412 b101_412_417

theorem b101_399_417 : Done 2 34 [⟨404,405,157,0⟩,⟨405,406,156,0⟩,⟨406,407,155,0⟩,⟨407,409,154,0⟩,⟨409,410,153,0⟩,⟨410,411,152,0⟩,⟨411,412,151,0⟩,⟨412,413,150,0⟩,⟨413,415,149,0⟩,⟨415,416,148,0⟩,⟨416,417,147,0⟩,⟨417,418,146,0⟩,⟨418,419,145,0⟩,⟨419,421,144,0⟩,⟨421,422,143,0⟩,⟨422,423,142,0⟩,⟨423,425,141,0⟩,⟨425,426,140,0⟩] :=
  join b101_399_408 b101_408_417

theorem b101_382_417 : Done 2 34 [⟨385,386,175,0⟩,⟨386,387,174,0⟩,⟨387,388,173,0⟩,⟨388,389,172,0⟩,⟨389,390,171,0⟩,⟨390,391,170,0⟩,⟨391,392,169,0⟩,⟨392,393,168,0⟩,⟨393,394,167,0⟩,⟨394,395,166,0⟩,⟨395,396,165,0⟩,⟨396,397,164,0⟩,⟨397,398,163,0⟩,⟨398,399,162,0⟩,⟨399,401,161,0⟩,⟨401,403,159,0⟩,⟨403,404,158,0⟩,⟨404,405,157,0⟩,⟨405,406,156,0⟩,⟨406,407,155,0⟩,⟨407,409,154,0⟩,⟨409,410,153,0⟩,⟨410,411,152,0⟩,⟨411,412,151,0⟩,⟨412,413,150,0⟩,⟨413,415,149,0⟩,⟨415,416,148,0⟩,⟨416,417,147,0⟩,⟨417,418,146,0⟩,⟨418,419,145,0⟩,⟨419,421,144,0⟩,⟨421,422,143,0⟩,⟨422,423,142,0⟩,⟨423,425,141,0⟩,⟨425,426,140,0⟩] :=
  join b101_382_399 b101_399_417

theorem b101_347_417 : Done 2 34 [⟨347,348,221,0⟩,⟨348,349,220,0⟩,⟨349,350,218,0⟩,⟨350,351,217,0⟩,⟨351,352,215,0⟩,⟨352,353,214,0⟩,⟨353,354,213,0⟩,⟨354,355,212,0⟩,⟨355,356,210,0⟩,⟨356,357,209,0⟩,⟨357,358,207,0⟩,⟨358,359,206,0⟩,⟨359,360,205,0⟩,⟨360,361,204,0⟩,⟨361,362,202,0⟩,⟨362,363,201,0⟩,⟨363,364,200,0⟩,⟨364,365,199,0⟩,⟨365,366,197,0⟩,⟨366,367,196,0⟩,⟨367,368,195,0⟩,⟨368,369,194,0⟩,⟨369,371,192,0⟩,⟨371,372,190,0⟩,⟨372,373,189,0⟩,⟨373,374,188,0⟩,⟨374,375,187,0⟩,⟨375,377,185,0⟩,⟨377,379,183,0⟩,⟨379,380,181,0⟩,⟨380,381,180,0⟩,⟨381,382,179,0⟩,⟨382,383,178,0⟩,⟨383,384,177,0⟩,⟨384,385,176,0⟩,⟨385,386,175,0⟩,⟨386,387,174,0⟩,⟨387,388,173,0⟩,⟨388,389,172,0⟩,⟨389,390,171,0⟩,⟨390,391,170,0⟩,⟨391,392,169,0⟩,⟨392,393,168,0⟩,⟨393,394,167,0⟩,⟨394,395,166,0⟩,⟨395,396,165,0⟩,⟨396,397,164,0⟩,⟨397,398,163,0⟩,⟨398,399,162,0⟩,⟨399,401,161,0⟩,⟨401,403,159,0⟩,⟨403,404,158,0⟩,⟨404,405,157,0⟩,⟨405,406,156,0⟩,⟨406,407,155,0⟩,⟨407,409,154,0⟩,⟨409,410,153,0⟩,⟨410,411,152,0⟩,⟨411,412,151,0⟩,⟨412,413,150,0⟩,⟨413,415,149,0⟩,⟨415,416,148,0⟩,⟨416,417,147,0⟩,⟨417,418,146,0⟩,⟨418,419,145,0⟩,⟨419,421,144,0⟩,⟨421,422,143,0⟩,⟨422,423,142,0⟩,⟨423,425,141,0⟩,⟨425,426,140,0⟩] :=
  join b101_347_382 b101_382_417

theorem b101_278_417 : Done 2 34 [⟨278,279,365,0⟩,⟨279,280,361,0⟩,⟨280,281,359,0⟩,⟨281,282,355,0⟩,⟨282,283,353,0⟩,⟨283,284,349,0⟩,⟨284,285,348,0⟩,⟨285,286,344,0⟩,⟨286,287,342,0⟩,⟨287,288,339,0⟩,⟨288,289,337,0⟩,⟨289,290,333,0⟩,⟨290,291,332,0⟩,⟨291,292,328,0⟩,⟨292,293,326,0⟩,⟨293,294,323,0⟩,⟨294,295,321,0⟩,⟨295,296,318,0⟩,⟨296,297,317,0⟩,⟨297,298,313,0⟩,⟨298,299,312,0⟩,⟨299,300,309,0⟩,⟨300,301,307,0⟩,⟨301,302,304,0⟩,⟨302,303,303,0⟩,⟨303,304,300,0⟩,⟨304,305,298,0⟩,⟨305,306,295,0⟩,⟨306,307,294,0⟩,⟨307,308,291,0⟩,⟨308,309,290,0⟩,⟨309,310,287,0⟩,⟨310,311,285,0⟩,⟨311,312,283,0⟩,⟨312,313,281,0⟩,⟨313,314,279,0⟩,⟨314,315,277,0⟩,⟨315,316,275,0⟩,⟨316,317,273,0⟩,⟨317,318,271,0⟩,⟨318,319,269,0⟩,⟨319,320,267,0⟩,⟨320,321,266,0⟩,⟨321,322,263,0⟩,⟨322,323,262,0⟩,⟨323,324,260,0⟩,⟨324,325,258,0⟩,⟨325,326,256,0⟩,⟨326,327,255,0⟩,⟨327,328,252,0⟩,⟨328,329,251,0⟩,⟨329,330,249,0⟩,⟨330,331,248,0⟩,⟨331,332,246,0⟩,⟨332,333,245,0⟩,⟨333,334,242,0⟩,⟨334,335,241,0⟩,⟨335,336,239,0⟩,⟨336,337,238,0⟩,⟨337,338,236,0⟩,⟨338,339,235,0⟩,⟨339,340,233,0⟩,⟨340,341,232,0⟩,⟨341,342,230,0⟩,⟨342,343,229,0⟩,⟨343,344,227,0⟩,⟨344,345,226,0⟩,⟨345,346,224,0⟩,⟨346,347,223,0⟩,⟨347,348,221,0⟩,⟨348,349,220,0⟩,⟨349,350,218,0⟩,⟨350,351,217,0⟩,⟨351,352,215,0⟩,⟨352,353,214,0⟩,⟨353,354,213,0⟩,⟨354,355,212,0⟩,⟨355,356,210,0⟩,⟨356,357,209,0⟩,⟨357,358,207,0⟩,⟨358,359,206,0⟩,⟨359,360,205,0⟩,⟨360,361,204,0⟩,⟨361,362,202,0⟩,⟨362,363,201,0⟩,⟨363,364,200,0⟩,⟨364,365,199,0⟩,⟨365,366,197,0⟩,⟨366,367,196,0⟩,⟨367,368,195,0⟩,⟨368,369,194,0⟩,⟨369,371,192,0⟩,⟨371,372,190,0⟩,⟨372,373,189,0⟩,⟨373,374,188,0⟩,⟨374,375,187,0⟩,⟨375,377,185,0⟩,⟨377,379,183,0⟩,⟨379,380,181,0⟩,⟨380,381,180,0⟩,⟨381,382,179,0⟩,⟨382,383,178,0⟩,⟨383,384,177,0⟩,⟨384,385,176,0⟩,⟨385,386,175,0⟩,⟨386,387,174,0⟩,⟨387,388,173,0⟩,⟨388,389,172,0⟩,⟨389,390,171,0⟩,⟨390,391,170,0⟩,⟨391,392,169,0⟩,⟨392,393,168,0⟩,⟨393,394,167,0⟩,⟨394,395,166,0⟩,⟨395,396,165,0⟩,⟨396,397,164,0⟩,⟨397,398,163,0⟩,⟨398,399,162,0⟩,⟨399,401,161,0⟩,⟨401,403,159,0⟩,⟨403,404,158,0⟩,⟨404,405,157,0⟩,⟨405,406,156,0⟩,⟨406,407,155,0⟩,⟨407,409,154,0⟩,⟨409,410,153,0⟩,⟨410,411,152,0⟩,⟨411,412,151,0⟩,⟨412,413,150,0⟩,⟨413,415,149,0⟩,⟨415,416,148,0⟩,⟨416,417,147,0⟩,⟨417,418,146,0⟩,⟨418,419,145,0⟩,⟨419,421,144,0⟩,⟨421,422,143,0⟩,⟨422,423,142,0⟩,⟨423,425,141,0⟩,⟨425,426,140,0⟩] :=
  join b101_278_347 b101_347_417

theorem b101_417_418 : Done 2 34 [⟨426,427,139,0⟩] :=
  one (R := 139) r101_2408

theorem b101_418_419 : Done 2 34 [⟨427,429,138,0⟩] :=
  one (R := 138) r101_2409

theorem b101_417_419 : Done 2 34 [⟨426,427,139,0⟩,⟨427,429,138,0⟩] :=
  join b101_417_418 b101_418_419

theorem b101_419_420 : Done 2 34 [⟨429,430,137,0⟩] :=
  one (R := 137) r101_2410

theorem b101_420_421 : Done 2 34 [⟨430,432,136,0⟩] :=
  one (R := 136) r101_2411

theorem b101_419_421 : Done 2 34 [⟨429,430,137,0⟩,⟨430,432,136,0⟩] :=
  join b101_419_420 b101_420_421

theorem b101_417_421 : Done 2 34 [⟨426,427,139,0⟩,⟨427,429,138,0⟩,⟨429,430,137,0⟩,⟨430,432,136,0⟩] :=
  join b101_417_419 b101_419_421

theorem b101_421_422 : Done 2 34 [⟨432,433,135,0⟩] :=
  one (R := 135) r101_2412

theorem b101_422_423 : Done 2 34 [⟨433,435,134,0⟩] :=
  one (R := 134) r101_2413

theorem b101_421_423 : Done 2 34 [⟨432,433,135,0⟩,⟨433,435,134,0⟩] :=
  join b101_421_422 b101_422_423

theorem b101_423_424 : Done 2 34 [⟨435,436,133,0⟩] :=
  one (R := 133) r101_2414

theorem b101_424_425 : Done 2 34 [⟨436,437,132,0⟩] :=
  one (R := 132) r101_2415

theorem b101_423_425 : Done 2 34 [⟨435,436,133,0⟩,⟨436,437,132,0⟩] :=
  join b101_423_424 b101_424_425

theorem b101_421_425 : Done 2 34 [⟨432,433,135,0⟩,⟨433,435,134,0⟩,⟨435,436,133,0⟩,⟨436,437,132,0⟩] :=
  join b101_421_423 b101_423_425

theorem b101_417_425 : Done 2 34 [⟨426,427,139,0⟩,⟨427,429,138,0⟩,⟨429,430,137,0⟩,⟨430,432,136,0⟩,⟨432,433,135,0⟩,⟨433,435,134,0⟩,⟨435,436,133,0⟩,⟨436,437,132,0⟩] :=
  join b101_417_421 b101_421_425

theorem b101_425_426 : Done 2 34 [⟨437,439,131,0⟩] :=
  one (R := 131) r101_2416

theorem b101_426_427 : Done 2 34 [⟨439,441,130,0⟩] :=
  one (R := 130) r101_2417

theorem b101_425_427 : Done 2 34 [⟨437,439,131,0⟩,⟨439,441,130,0⟩] :=
  join b101_425_426 b101_426_427

theorem b101_427_428 : Done 2 34 [⟨441,442,129,0⟩] :=
  one (R := 129) r101_2418

theorem b101_428_429 : Done 2 34 [⟨442,443,128,0⟩] :=
  one (R := 128) r101_2419

theorem b101_427_429 : Done 2 34 [⟨441,442,129,0⟩,⟨442,443,128,0⟩] :=
  join b101_427_428 b101_428_429

theorem b101_425_429 : Done 2 34 [⟨437,439,131,0⟩,⟨439,441,130,0⟩,⟨441,442,129,0⟩,⟨442,443,128,0⟩] :=
  join b101_425_427 b101_427_429

theorem b101_429_430 : Done 2 34 [⟨443,445,127,0⟩] :=
  one (R := 127) r101_2420

theorem b101_430_431 : Done 2 34 [⟨445,447,126,0⟩] :=
  one (R := 126) r101_2421

theorem b101_429_431 : Done 2 34 [⟨443,445,127,0⟩,⟨445,447,126,0⟩] :=
  join b101_429_430 b101_430_431

theorem b101_431_432 : Done 2 34 [⟨447,448,125,0⟩] :=
  one (R := 125) r101_2422

theorem b101_432_433 : Done 2 34 [⟨448,450,124,0⟩] :=
  one (R := 124) r101_2423

theorem b101_433_434 : Done 2 34 [⟨450,451,123,0⟩] :=
  one (R := 123) r101_2424

theorem b101_432_434 : Done 2 34 [⟨448,450,124,0⟩,⟨450,451,123,0⟩] :=
  join b101_432_433 b101_433_434

theorem b101_431_434 : Done 2 34 [⟨447,448,125,0⟩,⟨448,450,124,0⟩,⟨450,451,123,0⟩] :=
  join b101_431_432 b101_432_434

theorem b101_429_434 : Done 2 34 [⟨443,445,127,0⟩,⟨445,447,126,0⟩,⟨447,448,125,0⟩,⟨448,450,124,0⟩,⟨450,451,123,0⟩] :=
  join b101_429_431 b101_431_434

theorem b101_425_434 : Done 2 34 [⟨437,439,131,0⟩,⟨439,441,130,0⟩,⟨441,442,129,0⟩,⟨442,443,128,0⟩,⟨443,445,127,0⟩,⟨445,447,126,0⟩,⟨447,448,125,0⟩,⟨448,450,124,0⟩,⟨450,451,123,0⟩] :=
  join b101_425_429 b101_429_434

theorem b101_417_434 : Done 2 34 [⟨426,427,139,0⟩,⟨427,429,138,0⟩,⟨429,430,137,0⟩,⟨430,432,136,0⟩,⟨432,433,135,0⟩,⟨433,435,134,0⟩,⟨435,436,133,0⟩,⟨436,437,132,0⟩,⟨437,439,131,0⟩,⟨439,441,130,0⟩,⟨441,442,129,0⟩,⟨442,443,128,0⟩,⟨443,445,127,0⟩,⟨445,447,126,0⟩,⟨447,448,125,0⟩,⟨448,450,124,0⟩,⟨450,451,123,0⟩] :=
  join b101_417_425 b101_425_434

theorem b101_434_435 : Done 2 34 [⟨451,453,122,0⟩] :=
  one (R := 122) r101_2425

theorem b101_435_436 : Done 2 34 [⟨453,455,121,0⟩] :=
  one (R := 121) r101_2426

theorem b101_434_436 : Done 2 34 [⟨451,453,122,0⟩,⟨453,455,121,0⟩] :=
  join b101_434_435 b101_435_436

theorem b101_436_437 : Done 2 34 [⟨455,457,120,0⟩] :=
  one (R := 120) r101_2427

theorem b101_437_438 : Done 2 34 [⟨457,458,119,0⟩] :=
  one (R := 119) r101_2428

theorem b101_436_438 : Done 2 34 [⟨455,457,120,0⟩,⟨457,458,119,0⟩] :=
  join b101_436_437 b101_437_438

theorem b101_434_438 : Done 2 34 [⟨451,453,122,0⟩,⟨453,455,121,0⟩,⟨455,457,120,0⟩,⟨457,458,119,0⟩] :=
  join b101_434_436 b101_436_438

theorem b101_438_439 : Done 2 34 [⟨458,460,118,0⟩] :=
  one (R := 118) r101_2429

theorem b101_439_440 : Done 2 34 [⟨460,461,117,0⟩] :=
  one (R := 117) r101_2430

theorem b101_438_440 : Done 2 34 [⟨458,460,118,0⟩,⟨460,461,117,0⟩] :=
  join b101_438_439 b101_439_440

theorem b101_440_441 : Done 2 34 [⟨461,463,116,0⟩] :=
  one (R := 116) r101_2431

theorem b101_441_442 : Done 2 34 [⟨463,465,115,0⟩] :=
  one (R := 115) r101_2432

theorem b101_442_443 : Done 2 34 [⟨465,467,114,0⟩] :=
  one (R := 114) r101_2433

theorem b101_441_443 : Done 2 34 [⟨463,465,115,0⟩,⟨465,467,114,0⟩] :=
  join b101_441_442 b101_442_443

theorem b101_440_443 : Done 2 34 [⟨461,463,116,0⟩,⟨463,465,115,0⟩,⟨465,467,114,0⟩] :=
  join b101_440_441 b101_441_443

theorem b101_438_443 : Done 2 34 [⟨458,460,118,0⟩,⟨460,461,117,0⟩,⟨461,463,116,0⟩,⟨463,465,115,0⟩,⟨465,467,114,0⟩] :=
  join b101_438_440 b101_440_443

theorem b101_434_443 : Done 2 34 [⟨451,453,122,0⟩,⟨453,455,121,0⟩,⟨455,457,120,0⟩,⟨457,458,119,0⟩,⟨458,460,118,0⟩,⟨460,461,117,0⟩,⟨461,463,116,0⟩,⟨463,465,115,0⟩,⟨465,467,114,0⟩] :=
  join b101_434_438 b101_438_443

theorem b101_443_444 : Done 2 34 [⟨467,469,113,0⟩] :=
  one (R := 113) r101_2434

theorem b101_444_445 : Done 2 34 [⟨469,471,112,0⟩] :=
  one (R := 112) r101_2435

theorem b101_443_445 : Done 2 34 [⟨467,469,113,0⟩,⟨469,471,112,0⟩] :=
  join b101_443_444 b101_444_445

theorem b101_445_446 : Done 2 34 [⟨471,473,111,0⟩] :=
  one (R := 111) r101_2436

theorem b101_446_447 : Done 2 34 [⟨473,475,110,0⟩] :=
  one (R := 110) r101_2437

theorem b101_445_447 : Done 2 34 [⟨471,473,111,0⟩,⟨473,475,110,0⟩] :=
  join b101_445_446 b101_446_447

theorem b101_443_447 : Done 2 34 [⟨467,469,113,0⟩,⟨469,471,112,0⟩,⟨471,473,111,0⟩,⟨473,475,110,0⟩] :=
  join b101_443_445 b101_445_447

theorem b101_447_448 : Done 2 34 [⟨475,477,109,0⟩] :=
  one (R := 109) r101_2438

theorem b101_448_449 : Done 2 34 [⟨477,478,108,0⟩] :=
  one (R := 108) r101_2439

theorem b101_447_449 : Done 2 34 [⟨475,477,109,0⟩,⟨477,478,108,0⟩] :=
  join b101_447_448 b101_448_449

theorem b101_449_450 : Done 2 34 [⟨478,480,107,0⟩] :=
  one (R := 107) r101_2440

theorem b101_450_451 : Done 2 34 [⟨480,482,106,0⟩] :=
  one (R := 106) r101_2441

theorem b101_451_452 : Done 2 34 [⟨482,484,105,0⟩] :=
  one (R := 105) r101_2442

theorem b101_450_452 : Done 2 34 [⟨480,482,106,0⟩,⟨482,484,105,0⟩] :=
  join b101_450_451 b101_451_452

theorem b101_449_452 : Done 2 34 [⟨478,480,107,0⟩,⟨480,482,106,0⟩,⟨482,484,105,0⟩] :=
  join b101_449_450 b101_450_452

theorem b101_447_452 : Done 2 34 [⟨475,477,109,0⟩,⟨477,478,108,0⟩,⟨478,480,107,0⟩,⟨480,482,106,0⟩,⟨482,484,105,0⟩] :=
  join b101_447_449 b101_449_452

theorem b101_443_452 : Done 2 34 [⟨467,469,113,0⟩,⟨469,471,112,0⟩,⟨471,473,111,0⟩,⟨473,475,110,0⟩,⟨475,477,109,0⟩,⟨477,478,108,0⟩,⟨478,480,107,0⟩,⟨480,482,106,0⟩,⟨482,484,105,0⟩] :=
  join b101_443_447 b101_447_452

theorem b101_434_452 : Done 2 34 [⟨451,453,122,0⟩,⟨453,455,121,0⟩,⟨455,457,120,0⟩,⟨457,458,119,0⟩,⟨458,460,118,0⟩,⟨460,461,117,0⟩,⟨461,463,116,0⟩,⟨463,465,115,0⟩,⟨465,467,114,0⟩,⟨467,469,113,0⟩,⟨469,471,112,0⟩,⟨471,473,111,0⟩,⟨473,475,110,0⟩,⟨475,477,109,0⟩,⟨477,478,108,0⟩,⟨478,480,107,0⟩,⟨480,482,106,0⟩,⟨482,484,105,0⟩] :=
  join b101_434_443 b101_443_452

theorem b101_417_452 : Done 2 34 [⟨426,427,139,0⟩,⟨427,429,138,0⟩,⟨429,430,137,0⟩,⟨430,432,136,0⟩,⟨432,433,135,0⟩,⟨433,435,134,0⟩,⟨435,436,133,0⟩,⟨436,437,132,0⟩,⟨437,439,131,0⟩,⟨439,441,130,0⟩,⟨441,442,129,0⟩,⟨442,443,128,0⟩,⟨443,445,127,0⟩,⟨445,447,126,0⟩,⟨447,448,125,0⟩,⟨448,450,124,0⟩,⟨450,451,123,0⟩,⟨451,453,122,0⟩,⟨453,455,121,0⟩,⟨455,457,120,0⟩,⟨457,458,119,0⟩,⟨458,460,118,0⟩,⟨460,461,117,0⟩,⟨461,463,116,0⟩,⟨463,465,115,0⟩,⟨465,467,114,0⟩,⟨467,469,113,0⟩,⟨469,471,112,0⟩,⟨471,473,111,0⟩,⟨473,475,110,0⟩,⟨475,477,109,0⟩,⟨477,478,108,0⟩,⟨478,480,107,0⟩,⟨480,482,106,0⟩,⟨482,484,105,0⟩] :=
  join b101_417_434 b101_434_452

theorem b101_452_453 : Done 2 34 [⟨484,487,104,0⟩] :=
  one (R := 104) r101_2443

theorem b101_453_454 : Done 2 34 [⟨487,489,103,0⟩] :=
  one (R := 103) r101_2444

theorem b101_452_454 : Done 2 34 [⟨484,487,104,0⟩,⟨487,489,103,0⟩] :=
  join b101_452_453 b101_453_454

theorem b101_454_455 : Done 2 34 [⟨489,491,102,0⟩] :=
  one (R := 102) r101_2445

theorem b101_455_456 : Done 2 34 [⟨491,493,101,0⟩] :=
  one (R := 101) r101_2446

theorem b101_454_456 : Done 2 34 [⟨489,491,102,0⟩,⟨491,493,101,0⟩] :=
  join b101_454_455 b101_455_456

theorem b101_452_456 : Done 2 34 [⟨484,487,104,0⟩,⟨487,489,103,0⟩,⟨489,491,102,0⟩,⟨491,493,101,0⟩] :=
  join b101_452_454 b101_454_456

theorem b101_456_457 : Done 2 34 [⟨493,495,100,0⟩] :=
  one (R := 100) r101_2447

theorem b101_457_458 : Done 2 34 [⟨495,497,99,0⟩] :=
  one (R := 99) r101_2448

theorem b101_456_458 : Done 2 34 [⟨493,495,100,0⟩,⟨495,497,99,0⟩] :=
  join b101_456_457 b101_457_458

theorem b101_458_459 : Done 2 34 [⟨497,499,98,0⟩] :=
  one (R := 98) r101_2449

theorem b101_459_460 : Done 2 34 [⟨499,502,97,0⟩] :=
  one (R := 97) r101_2450

theorem b101_458_460 : Done 2 34 [⟨497,499,98,0⟩,⟨499,502,97,0⟩] :=
  join b101_458_459 b101_459_460

theorem b101_456_460 : Done 2 34 [⟨493,495,100,0⟩,⟨495,497,99,0⟩,⟨497,499,98,0⟩,⟨499,502,97,0⟩] :=
  join b101_456_458 b101_458_460

theorem b101_452_460 : Done 2 34 [⟨484,487,104,0⟩,⟨487,489,103,0⟩,⟨489,491,102,0⟩,⟨491,493,101,0⟩,⟨493,495,100,0⟩,⟨495,497,99,0⟩,⟨497,499,98,0⟩,⟨499,502,97,0⟩] :=
  join b101_452_456 b101_456_460

theorem b101_460_461 : Done 2 34 [⟨502,504,96,0⟩] :=
  one (R := 96) r101_2451

theorem b101_461_462 : Done 2 34 [⟨504,507,95,0⟩] :=
  one (R := 95) r101_2452

theorem b101_460_462 : Done 2 34 [⟨502,504,96,0⟩,⟨504,507,95,0⟩] :=
  join b101_460_461 b101_461_462

theorem b101_462_463 : Done 2 34 [⟨507,509,94,0⟩] :=
  one (R := 94) r101_2453

theorem b101_463_464 : Done 2 34 [⟨509,511,93,0⟩] :=
  one (R := 93) r101_2454

theorem b101_462_464 : Done 2 34 [⟨507,509,94,0⟩,⟨509,511,93,0⟩] :=
  join b101_462_463 b101_463_464

theorem b101_460_464 : Done 2 34 [⟨502,504,96,0⟩,⟨504,507,95,0⟩,⟨507,509,94,0⟩,⟨509,511,93,0⟩] :=
  join b101_460_462 b101_462_464

theorem b101_464_465 : Done 2 34 [⟨511,513,92,0⟩] :=
  one (R := 92) r101_2455

theorem b101_465_466 : Done 2 34 [⟨513,516,91,0⟩] :=
  one (R := 91) r101_2456

theorem b101_464_466 : Done 2 34 [⟨511,513,92,0⟩,⟨513,516,91,0⟩] :=
  join b101_464_465 b101_465_466

theorem b101_466_467 : Done 2 34 [⟨516,519,90,0⟩] :=
  one (R := 90) r101_2457

theorem b101_467_468 : Done 2 34 [⟨519,521,89,0⟩] :=
  one (R := 89) r101_2458

theorem b101_468_469 : Done 2 34 [⟨521,524,88,0⟩] :=
  one (R := 88) r101_2459

theorem b101_467_469 : Done 2 34 [⟨519,521,89,0⟩,⟨521,524,88,0⟩] :=
  join b101_467_468 b101_468_469

theorem b101_466_469 : Done 2 34 [⟨516,519,90,0⟩,⟨519,521,89,0⟩,⟨521,524,88,0⟩] :=
  join b101_466_467 b101_467_469

theorem b101_464_469 : Done 2 34 [⟨511,513,92,0⟩,⟨513,516,91,0⟩,⟨516,519,90,0⟩,⟨519,521,89,0⟩,⟨521,524,88,0⟩] :=
  join b101_464_466 b101_466_469

theorem b101_460_469 : Done 2 34 [⟨502,504,96,0⟩,⟨504,507,95,0⟩,⟨507,509,94,0⟩,⟨509,511,93,0⟩,⟨511,513,92,0⟩,⟨513,516,91,0⟩,⟨516,519,90,0⟩,⟨519,521,89,0⟩,⟨521,524,88,0⟩] :=
  join b101_460_464 b101_464_469

theorem b101_452_469 : Done 2 34 [⟨484,487,104,0⟩,⟨487,489,103,0⟩,⟨489,491,102,0⟩,⟨491,493,101,0⟩,⟨493,495,100,0⟩,⟨495,497,99,0⟩,⟨497,499,98,0⟩,⟨499,502,97,0⟩,⟨502,504,96,0⟩,⟨504,507,95,0⟩,⟨507,509,94,0⟩,⟨509,511,93,0⟩,⟨511,513,92,0⟩,⟨513,516,91,0⟩,⟨516,519,90,0⟩,⟨519,521,89,0⟩,⟨521,524,88,0⟩] :=
  join b101_452_460 b101_460_469

theorem b101_469_470 : Done 2 34 [⟨524,527,87,0⟩] :=
  one (R := 87) r101_2460

theorem b101_470_471 : Done 2 34 [⟨527,529,86,0⟩] :=
  one (R := 86) r101_2461

theorem b101_469_471 : Done 2 34 [⟨524,527,87,0⟩,⟨527,529,86,0⟩] :=
  join b101_469_470 b101_470_471

theorem b101_471_472 : Done 2 34 [⟨529,532,85,0⟩] :=
  one (R := 85) r101_2462

theorem b101_472_473 : Done 2 34 [⟨532,535,84,0⟩] :=
  one (R := 84) r101_2463

theorem b101_471_473 : Done 2 34 [⟨529,532,85,0⟩,⟨532,535,84,0⟩] :=
  join b101_471_472 b101_472_473

theorem b101_469_473 : Done 2 34 [⟨524,527,87,0⟩,⟨527,529,86,0⟩,⟨529,532,85,0⟩,⟨532,535,84,0⟩] :=
  join b101_469_471 b101_471_473

theorem b101_473_474 : Done 2 34 [⟨535,538,83,0⟩] :=
  one (R := 83) r101_2464

theorem b101_474_475 : Done 2 34 [⟨538,541,82,0⟩] :=
  one (R := 82) r101_2465

theorem b101_473_475 : Done 2 34 [⟨535,538,83,0⟩,⟨538,541,82,0⟩] :=
  join b101_473_474 b101_474_475

theorem b101_475_476 : Done 2 34 [⟨541,543,81,0⟩] :=
  one (R := 81) r101_2466

theorem b101_476_477 : Done 2 34 [⟨543,547,80,0⟩] :=
  one (R := 80) r101_2467

theorem b101_477_478 : Done 2 34 [⟨547,549,79,0⟩] :=
  one (R := 79) r101_2468

theorem b101_476_478 : Done 2 34 [⟨543,547,80,0⟩,⟨547,549,79,0⟩] :=
  join b101_476_477 b101_477_478

theorem b101_475_478 : Done 2 34 [⟨541,543,81,0⟩,⟨543,547,80,0⟩,⟨547,549,79,0⟩] :=
  join b101_475_476 b101_476_478

theorem b101_473_478 : Done 2 34 [⟨535,538,83,0⟩,⟨538,541,82,0⟩,⟨541,543,81,0⟩,⟨543,547,80,0⟩,⟨547,549,79,0⟩] :=
  join b101_473_475 b101_475_478

theorem b101_469_478 : Done 2 34 [⟨524,527,87,0⟩,⟨527,529,86,0⟩,⟨529,532,85,0⟩,⟨532,535,84,0⟩,⟨535,538,83,0⟩,⟨538,541,82,0⟩,⟨541,543,81,0⟩,⟨543,547,80,0⟩,⟨547,549,79,0⟩] :=
  join b101_469_473 b101_473_478

theorem b101_478_479 : Done 2 34 [⟨549,553,78,0⟩] :=
  one (R := 78) r101_2469

theorem b101_479_480 : Done 2 34 [⟨553,556,77,0⟩] :=
  one (R := 77) r101_2470

theorem b101_478_480 : Done 2 34 [⟨549,553,78,0⟩,⟨553,556,77,0⟩] :=
  join b101_478_479 b101_479_480

theorem b101_480_481 : Done 2 34 [⟨556,559,76,0⟩] :=
  one (R := 76) r101_2471

theorem b101_481_482 : Done 2 34 [⟨559,563,75,0⟩] :=
  one (R := 75) r101_2472

theorem b101_480_482 : Done 2 34 [⟨556,559,76,0⟩,⟨559,563,75,0⟩] :=
  join b101_480_481 b101_481_482

theorem b101_478_482 : Done 2 34 [⟨549,553,78,0⟩,⟨553,556,77,0⟩,⟨556,559,76,0⟩,⟨559,563,75,0⟩] :=
  join b101_478_480 b101_480_482

theorem b101_482_483 : Done 2 34 [⟨563,566,74,0⟩] :=
  one (R := 74) r101_2473

theorem b101_483_484 : Done 2 34 [⟨566,569,73,0⟩] :=
  one (R := 73) r101_2474

theorem b101_482_484 : Done 2 34 [⟨563,566,74,0⟩,⟨566,569,73,0⟩] :=
  join b101_482_483 b101_483_484

theorem b101_484_485 : Done 2 34 [⟨569,573,72,0⟩] :=
  one (R := 72) r101_2475

theorem b101_485_486 : Done 2 34 [⟨573,576,71,0⟩] :=
  one (R := 71) r101_2476

theorem b101_486_487 : Done 2 34 [⟨576,580,70,0⟩] :=
  one (R := 70) r101_2477

theorem b101_485_487 : Done 2 34 [⟨573,576,71,0⟩,⟨576,580,70,0⟩] :=
  join b101_485_486 b101_486_487

theorem b101_484_487 : Done 2 34 [⟨569,573,72,0⟩,⟨573,576,71,0⟩,⟨576,580,70,0⟩] :=
  join b101_484_485 b101_485_487

theorem b101_482_487 : Done 2 34 [⟨563,566,74,0⟩,⟨566,569,73,0⟩,⟨569,573,72,0⟩,⟨573,576,71,0⟩,⟨576,580,70,0⟩] :=
  join b101_482_484 b101_484_487

theorem b101_478_487 : Done 2 34 [⟨549,553,78,0⟩,⟨553,556,77,0⟩,⟨556,559,76,0⟩,⟨559,563,75,0⟩,⟨563,566,74,0⟩,⟨566,569,73,0⟩,⟨569,573,72,0⟩,⟨573,576,71,0⟩,⟨576,580,70,0⟩] :=
  join b101_478_482 b101_482_487

theorem b101_469_487 : Done 2 34 [⟨524,527,87,0⟩,⟨527,529,86,0⟩,⟨529,532,85,0⟩,⟨532,535,84,0⟩,⟨535,538,83,0⟩,⟨538,541,82,0⟩,⟨541,543,81,0⟩,⟨543,547,80,0⟩,⟨547,549,79,0⟩,⟨549,553,78,0⟩,⟨553,556,77,0⟩,⟨556,559,76,0⟩,⟨559,563,75,0⟩,⟨563,566,74,0⟩,⟨566,569,73,0⟩,⟨569,573,72,0⟩,⟨573,576,71,0⟩,⟨576,580,70,0⟩] :=
  join b101_469_478 b101_478_487

theorem b101_452_487 : Done 2 34 [⟨484,487,104,0⟩,⟨487,489,103,0⟩,⟨489,491,102,0⟩,⟨491,493,101,0⟩,⟨493,495,100,0⟩,⟨495,497,99,0⟩,⟨497,499,98,0⟩,⟨499,502,97,0⟩,⟨502,504,96,0⟩,⟨504,507,95,0⟩,⟨507,509,94,0⟩,⟨509,511,93,0⟩,⟨511,513,92,0⟩,⟨513,516,91,0⟩,⟨516,519,90,0⟩,⟨519,521,89,0⟩,⟨521,524,88,0⟩,⟨524,527,87,0⟩,⟨527,529,86,0⟩,⟨529,532,85,0⟩,⟨532,535,84,0⟩,⟨535,538,83,0⟩,⟨538,541,82,0⟩,⟨541,543,81,0⟩,⟨543,547,80,0⟩,⟨547,549,79,0⟩,⟨549,553,78,0⟩,⟨553,556,77,0⟩,⟨556,559,76,0⟩,⟨559,563,75,0⟩,⟨563,566,74,0⟩,⟨566,569,73,0⟩,⟨569,573,72,0⟩,⟨573,576,71,0⟩,⟨576,580,70,0⟩] :=
  join b101_452_469 b101_469_487

theorem b101_417_487 : Done 2 34 [⟨426,427,139,0⟩,⟨427,429,138,0⟩,⟨429,430,137,0⟩,⟨430,432,136,0⟩,⟨432,433,135,0⟩,⟨433,435,134,0⟩,⟨435,436,133,0⟩,⟨436,437,132,0⟩,⟨437,439,131,0⟩,⟨439,441,130,0⟩,⟨441,442,129,0⟩,⟨442,443,128,0⟩,⟨443,445,127,0⟩,⟨445,447,126,0⟩,⟨447,448,125,0⟩,⟨448,450,124,0⟩,⟨450,451,123,0⟩,⟨451,453,122,0⟩,⟨453,455,121,0⟩,⟨455,457,120,0⟩,⟨457,458,119,0⟩,⟨458,460,118,0⟩,⟨460,461,117,0⟩,⟨461,463,116,0⟩,⟨463,465,115,0⟩,⟨465,467,114,0⟩,⟨467,469,113,0⟩,⟨469,471,112,0⟩,⟨471,473,111,0⟩,⟨473,475,110,0⟩,⟨475,477,109,0⟩,⟨477,478,108,0⟩,⟨478,480,107,0⟩,⟨480,482,106,0⟩,⟨482,484,105,0⟩,⟨484,487,104,0⟩,⟨487,489,103,0⟩,⟨489,491,102,0⟩,⟨491,493,101,0⟩,⟨493,495,100,0⟩,⟨495,497,99,0⟩,⟨497,499,98,0⟩,⟨499,502,97,0⟩,⟨502,504,96,0⟩,⟨504,507,95,0⟩,⟨507,509,94,0⟩,⟨509,511,93,0⟩,⟨511,513,92,0⟩,⟨513,516,91,0⟩,⟨516,519,90,0⟩,⟨519,521,89,0⟩,⟨521,524,88,0⟩,⟨524,527,87,0⟩,⟨527,529,86,0⟩,⟨529,532,85,0⟩,⟨532,535,84,0⟩,⟨535,538,83,0⟩,⟨538,541,82,0⟩,⟨541,543,81,0⟩,⟨543,547,80,0⟩,⟨547,549,79,0⟩,⟨549,553,78,0⟩,⟨553,556,77,0⟩,⟨556,559,76,0⟩,⟨559,563,75,0⟩,⟨563,566,74,0⟩,⟨566,569,73,0⟩,⟨569,573,72,0⟩,⟨573,576,71,0⟩,⟨576,580,70,0⟩] :=
  join b101_417_452 b101_452_487

theorem b101_487_488 : Done 2 34 [⟨580,584,69,0⟩] :=
  one (R := 69) r101_2478

theorem b101_488_489 : Done 2 34 [⟨584,587,68,0⟩] :=
  one (R := 68) r101_2479

theorem b101_487_489 : Done 2 34 [⟨580,584,69,0⟩,⟨584,587,68,0⟩] :=
  join b101_487_488 b101_488_489

theorem b101_489_490 : Done 2 34 [⟨587,591,67,0⟩] :=
  one (R := 67) r101_2480

theorem b101_490_491 : Done 2 34 [⟨591,595,66,0⟩] :=
  one (R := 66) r101_2481

theorem b101_489_491 : Done 2 34 [⟨587,591,67,0⟩,⟨591,595,66,0⟩] :=
  join b101_489_490 b101_490_491

theorem b101_487_491 : Done 2 34 [⟨580,584,69,0⟩,⟨584,587,68,0⟩,⟨587,591,67,0⟩,⟨591,595,66,0⟩] :=
  join b101_487_489 b101_489_491

theorem b101_491_492 : Done 2 34 [⟨595,599,65,0⟩] :=
  one (R := 65) r101_2482

theorem b101_492_493 : Done 2 34 [⟨599,603,64,0⟩] :=
  one (R := 64) r101_2483

theorem b101_491_493 : Done 2 34 [⟨595,599,65,0⟩,⟨599,603,64,0⟩] :=
  join b101_491_492 b101_492_493

theorem b101_493_494 : Done 2 34 [⟨603,608,63,0⟩] :=
  one (R := 63) r101_2484

theorem b101_494_495 : Done 2 34 [⟨608,612,62,0⟩] :=
  one (R := 62) r101_2485

theorem b101_493_495 : Done 2 34 [⟨603,608,63,0⟩,⟨608,612,62,0⟩] :=
  join b101_493_494 b101_494_495

theorem b101_491_495 : Done 2 34 [⟨595,599,65,0⟩,⟨599,603,64,0⟩,⟨603,608,63,0⟩,⟨608,612,62,0⟩] :=
  join b101_491_493 b101_493_495

theorem b101_487_495 : Done 2 34 [⟨580,584,69,0⟩,⟨584,587,68,0⟩,⟨587,591,67,0⟩,⟨591,595,66,0⟩,⟨595,599,65,0⟩,⟨599,603,64,0⟩,⟨603,608,63,0⟩,⟨608,612,62,0⟩] :=
  join b101_487_491 b101_491_495

theorem b101_495_496 : Done 2 34 [⟨612,617,61,0⟩] :=
  one (R := 61) r101_2486

theorem b101_496_497 : Done 2 34 [⟨617,621,60,0⟩] :=
  one (R := 60) r101_2487

theorem b101_495_497 : Done 2 34 [⟨612,617,61,0⟩,⟨617,621,60,0⟩] :=
  join b101_495_496 b101_496_497

theorem b101_497_498 : Done 2 34 [⟨621,626,59,0⟩] :=
  one (R := 59) r101_2488

theorem b101_498_499 : Done 2 34 [⟨626,631,58,0⟩] :=
  one (R := 58) r101_2489

theorem b101_497_499 : Done 2 34 [⟨621,626,59,0⟩,⟨626,631,58,0⟩] :=
  join b101_497_498 b101_498_499

theorem b101_495_499 : Done 2 34 [⟨612,617,61,0⟩,⟨617,621,60,0⟩,⟨621,626,59,0⟩,⟨626,631,58,0⟩] :=
  join b101_495_497 b101_497_499

theorem b101_499_500 : Done 2 34 [⟨631,635,57,0⟩] :=
  one (R := 57) r101_2490

theorem b101_500_501 : Done 2 34 [⟨635,641,56,0⟩] :=
  one (R := 56) r101_2491

theorem b101_499_501 : Done 2 34 [⟨631,635,57,0⟩,⟨635,641,56,0⟩] :=
  join b101_499_500 b101_500_501

theorem b101_501_502 : Done 2 34 [⟨641,645,55,0⟩] :=
  one (R := 55) r101_2492

theorem b101_502_503 : Done 2 34 [⟨645,651,54,0⟩] :=
  one (R := 54) r101_2493

theorem b101_503_504 : Done 2 34 [⟨651,656,53,0⟩] :=
  one (R := 53) r101_2494

theorem b101_502_504 : Done 2 34 [⟨645,651,54,0⟩,⟨651,656,53,0⟩] :=
  join b101_502_503 b101_503_504

theorem b101_501_504 : Done 2 34 [⟨641,645,55,0⟩,⟨645,651,54,0⟩,⟨651,656,53,0⟩] :=
  join b101_501_502 b101_502_504

theorem b101_499_504 : Done 2 34 [⟨631,635,57,0⟩,⟨635,641,56,0⟩,⟨641,645,55,0⟩,⟨645,651,54,0⟩,⟨651,656,53,0⟩] :=
  join b101_499_501 b101_501_504

theorem b101_495_504 : Done 2 34 [⟨612,617,61,0⟩,⟨617,621,60,0⟩,⟨621,626,59,0⟩,⟨626,631,58,0⟩,⟨631,635,57,0⟩,⟨635,641,56,0⟩,⟨641,645,55,0⟩,⟨645,651,54,0⟩,⟨651,656,53,0⟩] :=
  join b101_495_499 b101_499_504

theorem b101_487_504 : Done 2 34 [⟨580,584,69,0⟩,⟨584,587,68,0⟩,⟨587,591,67,0⟩,⟨591,595,66,0⟩,⟨595,599,65,0⟩,⟨599,603,64,0⟩,⟨603,608,63,0⟩,⟨608,612,62,0⟩,⟨612,617,61,0⟩,⟨617,621,60,0⟩,⟨621,626,59,0⟩,⟨626,631,58,0⟩,⟨631,635,57,0⟩,⟨635,641,56,0⟩,⟨641,645,55,0⟩,⟨645,651,54,0⟩,⟨651,656,53,0⟩] :=
  join b101_487_495 b101_495_504

theorem b101_504_505 : Done 2 34 [⟨656,662,52,0⟩] :=
  one (R := 52) r101_2495

theorem b101_505_506 : Done 2 34 [⟨662,667,51,0⟩] :=
  one (R := 51) r101_2496

theorem b101_504_506 : Done 2 34 [⟨656,662,52,0⟩,⟨662,667,51,0⟩] :=
  join b101_504_505 b101_505_506

theorem b101_506_507 : Done 2 34 [⟨667,673,50,0⟩] :=
  one (R := 50) r101_2497

theorem b101_507_508 : Done 2 34 [⟨673,679,49,0⟩] :=
  one (R := 49) r101_2498

theorem b101_506_508 : Done 2 34 [⟨667,673,50,0⟩,⟨673,679,49,0⟩] :=
  join b101_506_507 b101_507_508

theorem b101_504_508 : Done 2 34 [⟨656,662,52,0⟩,⟨662,667,51,0⟩,⟨667,673,50,0⟩,⟨673,679,49,0⟩] :=
  join b101_504_506 b101_506_508

theorem b101_508_509 : Done 2 34 [⟨679,686,48,0⟩] :=
  one (R := 48) r101_2499

theorem b101_509_510 : Done 2 34 [⟨686,692,47,0⟩] :=
  one (R := 47) r101_2500

theorem b101_508_510 : Done 2 34 [⟨679,686,48,0⟩,⟨686,692,47,0⟩] :=
  join b101_508_509 b101_509_510

theorem b101_510_511 : Done 2 34 [⟨692,699,46,0⟩] :=
  one (R := 46) r101_2501

theorem b101_511_512 : Done 2 34 [⟨699,706,45,0⟩] :=
  one (R := 45) r101_2502

theorem b101_512_513 : Done 2 34 [⟨706,713,44,0⟩] :=
  one (R := 44) r101_2503

theorem b101_511_513 : Done 2 34 [⟨699,706,45,0⟩,⟨706,713,44,0⟩] :=
  join b101_511_512 b101_512_513

theorem b101_510_513 : Done 2 34 [⟨692,699,46,0⟩,⟨699,706,45,0⟩,⟨706,713,44,0⟩] :=
  join b101_510_511 b101_511_513

theorem b101_508_513 : Done 2 34 [⟨679,686,48,0⟩,⟨686,692,47,0⟩,⟨692,699,46,0⟩,⟨699,706,45,0⟩,⟨706,713,44,0⟩] :=
  join b101_508_510 b101_510_513

theorem b101_504_513 : Done 2 34 [⟨656,662,52,0⟩,⟨662,667,51,0⟩,⟨667,673,50,0⟩,⟨673,679,49,0⟩,⟨679,686,48,0⟩,⟨686,692,47,0⟩,⟨692,699,46,0⟩,⟨699,706,45,0⟩,⟨706,713,44,0⟩] :=
  join b101_504_508 b101_508_513

theorem b101_513_514 : Done 2 34 [⟨713,720,43,0⟩] :=
  one (R := 43) r101_2504

theorem b101_514_515 : Done 2 34 [⟨720,728,42,0⟩] :=
  one (R := 42) r101_2505

theorem b101_513_515 : Done 2 34 [⟨713,720,43,0⟩,⟨720,728,42,0⟩] :=
  join b101_513_514 b101_514_515

theorem b101_515_516 : Done 2 34 [⟨728,735,41,0⟩] :=
  one (R := 41) r101_2506

theorem b101_516_517 : Done 2 34 [⟨735,744,40,0⟩] :=
  one (R := 40) r101_2507

theorem b101_515_517 : Done 2 34 [⟨728,735,41,0⟩,⟨735,744,40,0⟩] :=
  join b101_515_516 b101_516_517

theorem b101_513_517 : Done 2 34 [⟨713,720,43,0⟩,⟨720,728,42,0⟩,⟨728,735,41,0⟩,⟨735,744,40,0⟩] :=
  join b101_513_515 b101_515_517

theorem b101_517_518 : Done 2 34 [⟨744,752,39,0⟩] :=
  one (R := 39) r101_2508

theorem b101_518_519 : Done 2 34 [⟨752,761,38,0⟩] :=
  one (R := 38) r101_2509

theorem b101_517_519 : Done 2 34 [⟨744,752,39,0⟩,⟨752,761,38,0⟩] :=
  join b101_517_518 b101_518_519

theorem b101_519_520 : Done 2 34 [⟨761,770,37,0⟩] :=
  one (R := 37) r101_2510

theorem b101_520_521 : Done 2 34 [⟨770,779,36,0⟩] :=
  one (R := 36) r101_2511

theorem b101_521_522 : Done 2 34 [⟨779,789,35,0⟩] :=
  one (R := 35) r101_2512

theorem b101_520_522 : Done 2 34 [⟨770,779,36,0⟩,⟨779,789,35,0⟩] :=
  join b101_520_521 b101_521_522

theorem b101_519_522 : Done 2 34 [⟨761,770,37,0⟩,⟨770,779,36,0⟩,⟨779,789,35,0⟩] :=
  join b101_519_520 b101_520_522

theorem b101_517_522 : Done 2 34 [⟨744,752,39,0⟩,⟨752,761,38,0⟩,⟨761,770,37,0⟩,⟨770,779,36,0⟩,⟨779,789,35,0⟩] :=
  join b101_517_519 b101_519_522

theorem b101_513_522 : Done 2 34 [⟨713,720,43,0⟩,⟨720,728,42,0⟩,⟨728,735,41,0⟩,⟨735,744,40,0⟩,⟨744,752,39,0⟩,⟨752,761,38,0⟩,⟨761,770,37,0⟩,⟨770,779,36,0⟩,⟨779,789,35,0⟩] :=
  join b101_513_517 b101_517_522

theorem b101_504_522 : Done 2 34 [⟨656,662,52,0⟩,⟨662,667,51,0⟩,⟨667,673,50,0⟩,⟨673,679,49,0⟩,⟨679,686,48,0⟩,⟨686,692,47,0⟩,⟨692,699,46,0⟩,⟨699,706,45,0⟩,⟨706,713,44,0⟩,⟨713,720,43,0⟩,⟨720,728,42,0⟩,⟨728,735,41,0⟩,⟨735,744,40,0⟩,⟨744,752,39,0⟩,⟨752,761,38,0⟩,⟨761,770,37,0⟩,⟨770,779,36,0⟩,⟨779,789,35,0⟩] :=
  join b101_504_513 b101_513_522

theorem b101_487_522 : Done 2 34 [⟨580,584,69,0⟩,⟨584,587,68,0⟩,⟨587,591,67,0⟩,⟨591,595,66,0⟩,⟨595,599,65,0⟩,⟨599,603,64,0⟩,⟨603,608,63,0⟩,⟨608,612,62,0⟩,⟨612,617,61,0⟩,⟨617,621,60,0⟩,⟨621,626,59,0⟩,⟨626,631,58,0⟩,⟨631,635,57,0⟩,⟨635,641,56,0⟩,⟨641,645,55,0⟩,⟨645,651,54,0⟩,⟨651,656,53,0⟩,⟨656,662,52,0⟩,⟨662,667,51,0⟩,⟨667,673,50,0⟩,⟨673,679,49,0⟩,⟨679,686,48,0⟩,⟨686,692,47,0⟩,⟨692,699,46,0⟩,⟨699,706,45,0⟩,⟨706,713,44,0⟩,⟨713,720,43,0⟩,⟨720,728,42,0⟩,⟨728,735,41,0⟩,⟨735,744,40,0⟩,⟨744,752,39,0⟩,⟨752,761,38,0⟩,⟨761,770,37,0⟩,⟨770,779,36,0⟩,⟨779,789,35,0⟩] :=
  join b101_487_504 b101_504_522

theorem b101_522_523 : Done 2 34 [⟨789,799,34,0⟩] :=
  one (R := 34) r101_2513

theorem b101_523_524 : Done 2 34 [⟨799,810,33,0⟩] :=
  one (R := 33) r101_2514

theorem b101_522_524 : Done 2 34 [⟨789,799,34,0⟩,⟨799,810,33,0⟩] :=
  join b101_522_523 b101_523_524

theorem b101_524_525 : Done 2 34 [⟨810,821,32,0⟩] :=
  one (R := 32) r101_2515

theorem b101_525_526 : Done 2 34 [⟨821,833,31,0⟩] :=
  one (R := 31) r101_2516

theorem b101_524_526 : Done 2 34 [⟨810,821,32,0⟩,⟨821,833,31,0⟩] :=
  join b101_524_525 b101_525_526

theorem b101_522_526 : Done 2 34 [⟨789,799,34,0⟩,⟨799,810,33,0⟩,⟨810,821,32,0⟩,⟨821,833,31,0⟩] :=
  join b101_522_524 b101_524_526

theorem b101_526_527 : Done 2 34 [⟨833,845,30,0⟩] :=
  one (R := 30) r101_2517

theorem b101_527_528 : Done 2 34 [⟨845,858,29,0⟩] :=
  one (R := 29) r101_2518

theorem b101_526_528 : Done 2 34 [⟨833,845,30,0⟩,⟨845,858,29,0⟩] :=
  join b101_526_527 b101_527_528

theorem b101_528_529 : Done 2 34 [⟨858,871,28,0⟩] :=
  one (R := 28) r101_2519

theorem b101_529_530 : Done 2 34 [⟨871,886,27,0⟩] :=
  one (R := 27) r101_2520

theorem b101_528_530 : Done 2 34 [⟨858,871,28,0⟩,⟨871,886,27,0⟩] :=
  join b101_528_529 b101_529_530

theorem b101_526_530 : Done 2 34 [⟨833,845,30,0⟩,⟨845,858,29,0⟩,⟨858,871,28,0⟩,⟨871,886,27,0⟩] :=
  join b101_526_528 b101_528_530

theorem b101_522_530 : Done 2 34 [⟨789,799,34,0⟩,⟨799,810,33,0⟩,⟨810,821,32,0⟩,⟨821,833,31,0⟩,⟨833,845,30,0⟩,⟨845,858,29,0⟩,⟨858,871,28,0⟩,⟨871,886,27,0⟩] :=
  join b101_522_526 b101_526_530

theorem b101_530_531 : Done 2 34 [⟨886,901,26,0⟩] :=
  one (R := 26) r101_2521

theorem b101_531_532 : Done 2 34 [⟨901,917,25,0⟩] :=
  one (R := 25) r101_2522

theorem b101_530_532 : Done 2 34 [⟨886,901,26,0⟩,⟨901,917,25,0⟩] :=
  join b101_530_531 b101_531_532

theorem b101_532_533 : Done 2 34 [⟨917,933,24,0⟩] :=
  one (R := 24) r101_2523

theorem b101_533_534 : Done 2 34 [⟨933,951,23,0⟩] :=
  one (R := 23) r101_2524

theorem b101_532_534 : Done 2 34 [⟨917,933,24,0⟩,⟨933,951,23,0⟩] :=
  join b101_532_533 b101_533_534

theorem b101_530_534 : Done 2 34 [⟨886,901,26,0⟩,⟨901,917,25,0⟩,⟨917,933,24,0⟩,⟨933,951,23,0⟩] :=
  join b101_530_532 b101_532_534

theorem b101_534_535 : Done 2 34 [⟨951,970,22,0⟩] :=
  one (R := 22) r101_2525

theorem b101_535_536 : Done 2 34 [⟨970,991,21,0⟩] :=
  one (R := 21) r101_2526

theorem b101_534_536 : Done 2 34 [⟨951,970,22,0⟩,⟨970,991,21,0⟩] :=
  join b101_534_535 b101_535_536

theorem b101_536_537 : Done 2 34 [⟨991,1012,20,0⟩] :=
  one (R := 20) r101_2527

theorem b101_537_538 : Done 2 34 [⟨1012,1035,19,0⟩] :=
  one (R := 19) r101_2528

theorem b101_538_539 : Done 2 34 [⟨1035,1061,18,0⟩] :=
  one (R := 18) r101_2529

theorem b101_537_539 : Done 2 34 [⟨1012,1035,19,0⟩,⟨1035,1061,18,0⟩] :=
  join b101_537_538 b101_538_539

theorem b101_536_539 : Done 2 34 [⟨991,1012,20,0⟩,⟨1012,1035,19,0⟩,⟨1035,1061,18,0⟩] :=
  join b101_536_537 b101_537_539

theorem b101_534_539 : Done 2 34 [⟨951,970,22,0⟩,⟨970,991,21,0⟩,⟨991,1012,20,0⟩,⟨1012,1035,19,0⟩,⟨1035,1061,18,0⟩] :=
  join b101_534_536 b101_536_539

theorem b101_530_539 : Done 2 34 [⟨886,901,26,0⟩,⟨901,917,25,0⟩,⟨917,933,24,0⟩,⟨933,951,23,0⟩,⟨951,970,22,0⟩,⟨970,991,21,0⟩,⟨991,1012,20,0⟩,⟨1012,1035,19,0⟩,⟨1035,1061,18,0⟩] :=
  join b101_530_534 b101_534_539

theorem b101_522_539 : Done 2 34 [⟨789,799,34,0⟩,⟨799,810,33,0⟩,⟨810,821,32,0⟩,⟨821,833,31,0⟩,⟨833,845,30,0⟩,⟨845,858,29,0⟩,⟨858,871,28,0⟩,⟨871,886,27,0⟩,⟨886,901,26,0⟩,⟨901,917,25,0⟩,⟨917,933,24,0⟩,⟨933,951,23,0⟩,⟨951,970,22,0⟩,⟨970,991,21,0⟩,⟨991,1012,20,0⟩,⟨1012,1035,19,0⟩,⟨1035,1061,18,0⟩] :=
  join b101_522_530 b101_530_539

theorem b101_539_540 : Done 2 34 [⟨1061,1088,17,0⟩] :=
  one (R := 17) r101_2530

theorem b101_540_541 : Done 2 34 [⟨1088,1117,16,0⟩] :=
  one (R := 16) r101_2531

theorem b101_539_541 : Done 2 34 [⟨1061,1088,17,0⟩,⟨1088,1117,16,0⟩] :=
  join b101_539_540 b101_540_541

theorem b101_541_542 : Done 2 34 [⟨1117,1150,15,0⟩] :=
  one (R := 15) r101_2532

theorem b101_542_543 : Done 2 34 [⟨1150,1186,14,0⟩] :=
  one (R := 14) r101_2533

theorem b101_541_543 : Done 2 34 [⟨1117,1150,15,0⟩,⟨1150,1186,14,0⟩] :=
  join b101_541_542 b101_542_543

theorem b101_539_543 : Done 2 34 [⟨1061,1088,17,0⟩,⟨1088,1117,16,0⟩,⟨1117,1150,15,0⟩,⟨1150,1186,14,0⟩] :=
  join b101_539_541 b101_541_543

theorem b101_543_544 : Done 2 34 [⟨1186,1245,13,0⟩] :=
  one (R := 13) r101_2534

theorem b101_544_545 : Done 2 34 [⟨1245,1313,12,0⟩] :=
  one (R := 12) r101_2535

theorem b101_543_545 : Done 2 34 [⟨1186,1245,13,0⟩,⟨1245,1313,12,0⟩] :=
  join b101_543_544 b101_544_545

theorem b101_545_546 : Done 2 34 [⟨1313,1391,11,0⟩] :=
  one (R := 11) r101_2536

theorem b101_546_547 : Done 2 34 [⟨1391,1483,10,0⟩] :=
  one (R := 10) r101_2537

theorem b101_547_548 : Done 2 34 [⟨1483,1590,9,0⟩] :=
  one (R := 9) r101_2538

theorem b101_546_548 : Done 2 34 [⟨1391,1483,10,0⟩,⟨1483,1590,9,0⟩] :=
  join b101_546_547 b101_547_548

theorem b101_545_548 : Done 2 34 [⟨1313,1391,11,0⟩,⟨1391,1483,10,0⟩,⟨1483,1590,9,0⟩] :=
  join b101_545_546 b101_546_548

theorem b101_543_548 : Done 2 34 [⟨1186,1245,13,0⟩,⟨1245,1313,12,0⟩,⟨1313,1391,11,0⟩,⟨1391,1483,10,0⟩,⟨1483,1590,9,0⟩] :=
  join b101_543_545 b101_545_548

theorem b101_539_548 : Done 2 34 [⟨1061,1088,17,0⟩,⟨1088,1117,16,0⟩,⟨1117,1150,15,0⟩,⟨1150,1186,14,0⟩,⟨1186,1245,13,0⟩,⟨1245,1313,12,0⟩,⟨1313,1391,11,0⟩,⟨1391,1483,10,0⟩,⟨1483,1590,9,0⟩] :=
  join b101_539_543 b101_543_548

theorem b101_548_549 : Done 2 34 [⟨1590,1720,8,0⟩] :=
  one (R := 8) r101_2539

theorem b101_549_550 : Done 2 34 [⟨1720,1881,7,0⟩] :=
  one (R := 7) r101_2540

theorem b101_548_550 : Done 2 34 [⟨1590,1720,8,0⟩,⟨1720,1881,7,0⟩] :=
  join b101_548_549 b101_549_550

theorem b101_550_551 : Done 2 34 [⟨1881,2084,6,0⟩] :=
  one (R := 6) r101_2541

theorem b101_551_552 : Done 2 34 [⟨2084,2353,5,0⟩] :=
  one (R := 5) r101_2542

theorem b101_550_552 : Done 2 34 [⟨1881,2084,6,0⟩,⟨2084,2353,5,0⟩] :=
  join b101_550_551 b101_551_552

theorem b101_548_552 : Done 2 34 [⟨1590,1720,8,0⟩,⟨1720,1881,7,0⟩,⟨1881,2084,6,0⟩,⟨2084,2353,5,0⟩] :=
  join b101_548_550 b101_550_552

theorem b101_552_553 : Done 2 34 [⟨2353,2731,4,0⟩] :=
  one (R := 4) r101_2543

theorem j101_3107 : Rect 2 34 2731 3308 1 4 :=
  vert r101_2544 r101_2545

theorem b101_553_554 : Done 2 34 [⟨2731,3308,3,0⟩] :=
  one (R := 3) j101_3107

theorem b101_552_554 : Done 2 34 [⟨2353,2731,4,0⟩,⟨2731,3308,3,0⟩] :=
  join b101_552_553 b101_553_554

theorem j101_3110 : Rect 2 34 3308 4335 1 3 :=
  vert r101_2546 r101_2547

theorem b101_554_555 : Done 2 34 [⟨3308,4335,2,0⟩] :=
  one (R := 2) j101_3110

theorem j101_3112 : Rect 2 34 4335 6881 1 2 :=
  vert r101_2548 r101_2549

theorem b101_555_556 : Done 2 34 [⟨4335,6881,1,0⟩] :=
  one (R := 1) j101_3112

theorem b101_556_557 : Done 2 34 [⟨6881,10923,0,0⟩] :=
  one (R := 0) (show Rect 2 34 6881 10923 1 1 from fun _ _ _ _ h k => (Nat.not_lt_of_ge h k).elim)

theorem b101_555_557 : Done 2 34 [⟨4335,6881,1,0⟩,⟨6881,10923,0,0⟩] :=
  join b101_555_556 b101_556_557

theorem b101_554_557 : Done 2 34 [⟨3308,4335,2,0⟩,⟨4335,6881,1,0⟩,⟨6881,10923,0,0⟩] :=
  join b101_554_555 b101_555_557

theorem b101_552_557 : Done 2 34 [⟨2353,2731,4,0⟩,⟨2731,3308,3,0⟩,⟨3308,4335,2,0⟩,⟨4335,6881,1,0⟩,⟨6881,10923,0,0⟩] :=
  join b101_552_554 b101_554_557

theorem b101_548_557 : Done 2 34 [⟨1590,1720,8,0⟩,⟨1720,1881,7,0⟩,⟨1881,2084,6,0⟩,⟨2084,2353,5,0⟩,⟨2353,2731,4,0⟩,⟨2731,3308,3,0⟩,⟨3308,4335,2,0⟩,⟨4335,6881,1,0⟩,⟨6881,10923,0,0⟩] :=
  join b101_548_552 b101_552_557

theorem b101_539_557 : Done 2 34 [⟨1061,1088,17,0⟩,⟨1088,1117,16,0⟩,⟨1117,1150,15,0⟩,⟨1150,1186,14,0⟩,⟨1186,1245,13,0⟩,⟨1245,1313,12,0⟩,⟨1313,1391,11,0⟩,⟨1391,1483,10,0⟩,⟨1483,1590,9,0⟩,⟨1590,1720,8,0⟩,⟨1720,1881,7,0⟩,⟨1881,2084,6,0⟩,⟨2084,2353,5,0⟩,⟨2353,2731,4,0⟩,⟨2731,3308,3,0⟩,⟨3308,4335,2,0⟩,⟨4335,6881,1,0⟩,⟨6881,10923,0,0⟩] :=
  join b101_539_548 b101_548_557

theorem b101_522_557 : Done 2 34 [⟨789,799,34,0⟩,⟨799,810,33,0⟩,⟨810,821,32,0⟩,⟨821,833,31,0⟩,⟨833,845,30,0⟩,⟨845,858,29,0⟩,⟨858,871,28,0⟩,⟨871,886,27,0⟩,⟨886,901,26,0⟩,⟨901,917,25,0⟩,⟨917,933,24,0⟩,⟨933,951,23,0⟩,⟨951,970,22,0⟩,⟨970,991,21,0⟩,⟨991,1012,20,0⟩,⟨1012,1035,19,0⟩,⟨1035,1061,18,0⟩,⟨1061,1088,17,0⟩,⟨1088,1117,16,0⟩,⟨1117,1150,15,0⟩,⟨1150,1186,14,0⟩,⟨1186,1245,13,0⟩,⟨1245,1313,12,0⟩,⟨1313,1391,11,0⟩,⟨1391,1483,10,0⟩,⟨1483,1590,9,0⟩,⟨1590,1720,8,0⟩,⟨1720,1881,7,0⟩,⟨1881,2084,6,0⟩,⟨2084,2353,5,0⟩,⟨2353,2731,4,0⟩,⟨2731,3308,3,0⟩,⟨3308,4335,2,0⟩,⟨4335,6881,1,0⟩,⟨6881,10923,0,0⟩] :=
  join b101_522_539 b101_539_557

theorem b101_487_557 : Done 2 34 [⟨580,584,69,0⟩,⟨584,587,68,0⟩,⟨587,591,67,0⟩,⟨591,595,66,0⟩,⟨595,599,65,0⟩,⟨599,603,64,0⟩,⟨603,608,63,0⟩,⟨608,612,62,0⟩,⟨612,617,61,0⟩,⟨617,621,60,0⟩,⟨621,626,59,0⟩,⟨626,631,58,0⟩,⟨631,635,57,0⟩,⟨635,641,56,0⟩,⟨641,645,55,0⟩,⟨645,651,54,0⟩,⟨651,656,53,0⟩,⟨656,662,52,0⟩,⟨662,667,51,0⟩,⟨667,673,50,0⟩,⟨673,679,49,0⟩,⟨679,686,48,0⟩,⟨686,692,47,0⟩,⟨692,699,46,0⟩,⟨699,706,45,0⟩,⟨706,713,44,0⟩,⟨713,720,43,0⟩,⟨720,728,42,0⟩,⟨728,735,41,0⟩,⟨735,744,40,0⟩,⟨744,752,39,0⟩,⟨752,761,38,0⟩,⟨761,770,37,0⟩,⟨770,779,36,0⟩,⟨779,789,35,0⟩,⟨789,799,34,0⟩,⟨799,810,33,0⟩,⟨810,821,32,0⟩,⟨821,833,31,0⟩,⟨833,845,30,0⟩,⟨845,858,29,0⟩,⟨858,871,28,0⟩,⟨871,886,27,0⟩,⟨886,901,26,0⟩,⟨901,917,25,0⟩,⟨917,933,24,0⟩,⟨933,951,23,0⟩,⟨951,970,22,0⟩,⟨970,991,21,0⟩,⟨991,1012,20,0⟩,⟨1012,1035,19,0⟩,⟨1035,1061,18,0⟩,⟨1061,1088,17,0⟩,⟨1088,1117,16,0⟩,⟨1117,1150,15,0⟩,⟨1150,1186,14,0⟩,⟨1186,1245,13,0⟩,⟨1245,1313,12,0⟩,⟨1313,1391,11,0⟩,⟨1391,1483,10,0⟩,⟨1483,1590,9,0⟩,⟨1590,1720,8,0⟩,⟨1720,1881,7,0⟩,⟨1881,2084,6,0⟩,⟨2084,2353,5,0⟩,⟨2353,2731,4,0⟩,⟨2731,3308,3,0⟩,⟨3308,4335,2,0⟩,⟨4335,6881,1,0⟩,⟨6881,10923,0,0⟩] :=
  join b101_487_522 b101_522_557

theorem b101_417_557 : Done 2 34 [⟨426,427,139,0⟩,⟨427,429,138,0⟩,⟨429,430,137,0⟩,⟨430,432,136,0⟩,⟨432,433,135,0⟩,⟨433,435,134,0⟩,⟨435,436,133,0⟩,⟨436,437,132,0⟩,⟨437,439,131,0⟩,⟨439,441,130,0⟩,⟨441,442,129,0⟩,⟨442,443,128,0⟩,⟨443,445,127,0⟩,⟨445,447,126,0⟩,⟨447,448,125,0⟩,⟨448,450,124,0⟩,⟨450,451,123,0⟩,⟨451,453,122,0⟩,⟨453,455,121,0⟩,⟨455,457,120,0⟩,⟨457,458,119,0⟩,⟨458,460,118,0⟩,⟨460,461,117,0⟩,⟨461,463,116,0⟩,⟨463,465,115,0⟩,⟨465,467,114,0⟩,⟨467,469,113,0⟩,⟨469,471,112,0⟩,⟨471,473,111,0⟩,⟨473,475,110,0⟩,⟨475,477,109,0⟩,⟨477,478,108,0⟩,⟨478,480,107,0⟩,⟨480,482,106,0⟩,⟨482,484,105,0⟩,⟨484,487,104,0⟩,⟨487,489,103,0⟩,⟨489,491,102,0⟩,⟨491,493,101,0⟩,⟨493,495,100,0⟩,⟨495,497,99,0⟩,⟨497,499,98,0⟩,⟨499,502,97,0⟩,⟨502,504,96,0⟩,⟨504,507,95,0⟩,⟨507,509,94,0⟩,⟨509,511,93,0⟩,⟨511,513,92,0⟩,⟨513,516,91,0⟩,⟨516,519,90,0⟩,⟨519,521,89,0⟩,⟨521,524,88,0⟩,⟨524,527,87,0⟩,⟨527,529,86,0⟩,⟨529,532,85,0⟩,⟨532,535,84,0⟩,⟨535,538,83,0⟩,⟨538,541,82,0⟩,⟨541,543,81,0⟩,⟨543,547,80,0⟩,⟨547,549,79,0⟩,⟨549,553,78,0⟩,⟨553,556,77,0⟩,⟨556,559,76,0⟩,⟨559,563,75,0⟩,⟨563,566,74,0⟩,⟨566,569,73,0⟩,⟨569,573,72,0⟩,⟨573,576,71,0⟩,⟨576,580,70,0⟩,⟨580,584,69,0⟩,⟨584,587,68,0⟩,⟨587,591,67,0⟩,⟨591,595,66,0⟩,⟨595,599,65,0⟩,⟨599,603,64,0⟩,⟨603,608,63,0⟩,⟨608,612,62,0⟩,⟨612,617,61,0⟩,⟨617,621,60,0⟩,⟨621,626,59,0⟩,⟨626,631,58,0⟩,⟨631,635,57,0⟩,⟨635,641,56,0⟩,⟨641,645,55,0⟩,⟨645,651,54,0⟩,⟨651,656,53,0⟩,⟨656,662,52,0⟩,⟨662,667,51,0⟩,⟨667,673,50,0⟩,⟨673,679,49,0⟩,⟨679,686,48,0⟩,⟨686,692,47,0⟩,⟨692,699,46,0⟩,⟨699,706,45,0⟩,⟨706,713,44,0⟩,⟨713,720,43,0⟩,⟨720,728,42,0⟩,⟨728,735,41,0⟩,⟨735,744,40,0⟩,⟨744,752,39,0⟩,⟨752,761,38,0⟩,⟨761,770,37,0⟩,⟨770,779,36,0⟩,⟨779,789,35,0⟩,⟨789,799,34,0⟩,⟨799,810,33,0⟩,⟨810,821,32,0⟩,⟨821,833,31,0⟩,⟨833,845,30,0⟩,⟨845,858,29,0⟩,⟨858,871,28,0⟩,⟨871,886,27,0⟩,⟨886,901,26,0⟩,⟨901,917,25,0⟩,⟨917,933,24,0⟩,⟨933,951,23,0⟩,⟨951,970,22,0⟩,⟨970,991,21,0⟩,⟨991,1012,20,0⟩,⟨1012,1035,19,0⟩,⟨1035,1061,18,0⟩,⟨1061,1088,17,0⟩,⟨1088,1117,16,0⟩,⟨1117,1150,15,0⟩,⟨1150,1186,14,0⟩,⟨1186,1245,13,0⟩,⟨1245,1313,12,0⟩,⟨1313,1391,11,0⟩,⟨1391,1483,10,0⟩,⟨1483,1590,9,0⟩,⟨1590,1720,8,0⟩,⟨1720,1881,7,0⟩,⟨1881,2084,6,0⟩,⟨2084,2353,5,0⟩,⟨2353,2731,4,0⟩,⟨2731,3308,3,0⟩,⟨3308,4335,2,0⟩,⟨4335,6881,1,0⟩,⟨6881,10923,0,0⟩] :=
  join b101_417_487 b101_487_557

theorem b101_278_557 : Done 2 34 [⟨278,279,365,0⟩,⟨279,280,361,0⟩,⟨280,281,359,0⟩,⟨281,282,355,0⟩,⟨282,283,353,0⟩,⟨283,284,349,0⟩,⟨284,285,348,0⟩,⟨285,286,344,0⟩,⟨286,287,342,0⟩,⟨287,288,339,0⟩,⟨288,289,337,0⟩,⟨289,290,333,0⟩,⟨290,291,332,0⟩,⟨291,292,328,0⟩,⟨292,293,326,0⟩,⟨293,294,323,0⟩,⟨294,295,321,0⟩,⟨295,296,318,0⟩,⟨296,297,317,0⟩,⟨297,298,313,0⟩,⟨298,299,312,0⟩,⟨299,300,309,0⟩,⟨300,301,307,0⟩,⟨301,302,304,0⟩,⟨302,303,303,0⟩,⟨303,304,300,0⟩,⟨304,305,298,0⟩,⟨305,306,295,0⟩,⟨306,307,294,0⟩,⟨307,308,291,0⟩,⟨308,309,290,0⟩,⟨309,310,287,0⟩,⟨310,311,285,0⟩,⟨311,312,283,0⟩,⟨312,313,281,0⟩,⟨313,314,279,0⟩,⟨314,315,277,0⟩,⟨315,316,275,0⟩,⟨316,317,273,0⟩,⟨317,318,271,0⟩,⟨318,319,269,0⟩,⟨319,320,267,0⟩,⟨320,321,266,0⟩,⟨321,322,263,0⟩,⟨322,323,262,0⟩,⟨323,324,260,0⟩,⟨324,325,258,0⟩,⟨325,326,256,0⟩,⟨326,327,255,0⟩,⟨327,328,252,0⟩,⟨328,329,251,0⟩,⟨329,330,249,0⟩,⟨330,331,248,0⟩,⟨331,332,246,0⟩,⟨332,333,245,0⟩,⟨333,334,242,0⟩,⟨334,335,241,0⟩,⟨335,336,239,0⟩,⟨336,337,238,0⟩,⟨337,338,236,0⟩,⟨338,339,235,0⟩,⟨339,340,233,0⟩,⟨340,341,232,0⟩,⟨341,342,230,0⟩,⟨342,343,229,0⟩,⟨343,344,227,0⟩,⟨344,345,226,0⟩,⟨345,346,224,0⟩,⟨346,347,223,0⟩,⟨347,348,221,0⟩,⟨348,349,220,0⟩,⟨349,350,218,0⟩,⟨350,351,217,0⟩,⟨351,352,215,0⟩,⟨352,353,214,0⟩,⟨353,354,213,0⟩,⟨354,355,212,0⟩,⟨355,356,210,0⟩,⟨356,357,209,0⟩,⟨357,358,207,0⟩,⟨358,359,206,0⟩,⟨359,360,205,0⟩,⟨360,361,204,0⟩,⟨361,362,202,0⟩,⟨362,363,201,0⟩,⟨363,364,200,0⟩,⟨364,365,199,0⟩,⟨365,366,197,0⟩,⟨366,367,196,0⟩,⟨367,368,195,0⟩,⟨368,369,194,0⟩,⟨369,371,192,0⟩,⟨371,372,190,0⟩,⟨372,373,189,0⟩,⟨373,374,188,0⟩,⟨374,375,187,0⟩,⟨375,377,185,0⟩,⟨377,379,183,0⟩,⟨379,380,181,0⟩,⟨380,381,180,0⟩,⟨381,382,179,0⟩,⟨382,383,178,0⟩,⟨383,384,177,0⟩,⟨384,385,176,0⟩,⟨385,386,175,0⟩,⟨386,387,174,0⟩,⟨387,388,173,0⟩,⟨388,389,172,0⟩,⟨389,390,171,0⟩,⟨390,391,170,0⟩,⟨391,392,169,0⟩,⟨392,393,168,0⟩,⟨393,394,167,0⟩,⟨394,395,166,0⟩,⟨395,396,165,0⟩,⟨396,397,164,0⟩,⟨397,398,163,0⟩,⟨398,399,162,0⟩,⟨399,401,161,0⟩,⟨401,403,159,0⟩,⟨403,404,158,0⟩,⟨404,405,157,0⟩,⟨405,406,156,0⟩,⟨406,407,155,0⟩,⟨407,409,154,0⟩,⟨409,410,153,0⟩,⟨410,411,152,0⟩,⟨411,412,151,0⟩,⟨412,413,150,0⟩,⟨413,415,149,0⟩,⟨415,416,148,0⟩,⟨416,417,147,0⟩,⟨417,418,146,0⟩,⟨418,419,145,0⟩,⟨419,421,144,0⟩,⟨421,422,143,0⟩,⟨422,423,142,0⟩,⟨423,425,141,0⟩,⟨425,426,140,0⟩,⟨426,427,139,0⟩,⟨427,429,138,0⟩,⟨429,430,137,0⟩,⟨430,432,136,0⟩,⟨432,433,135,0⟩,⟨433,435,134,0⟩,⟨435,436,133,0⟩,⟨436,437,132,0⟩,⟨437,439,131,0⟩,⟨439,441,130,0⟩,⟨441,442,129,0⟩,⟨442,443,128,0⟩,⟨443,445,127,0⟩,⟨445,447,126,0⟩,⟨447,448,125,0⟩,⟨448,450,124,0⟩,⟨450,451,123,0⟩,⟨451,453,122,0⟩,⟨453,455,121,0⟩,⟨455,457,120,0⟩,⟨457,458,119,0⟩,⟨458,460,118,0⟩,⟨460,461,117,0⟩,⟨461,463,116,0⟩,⟨463,465,115,0⟩,⟨465,467,114,0⟩,⟨467,469,113,0⟩,⟨469,471,112,0⟩,⟨471,473,111,0⟩,⟨473,475,110,0⟩,⟨475,477,109,0⟩,⟨477,478,108,0⟩,⟨478,480,107,0⟩,⟨480,482,106,0⟩,⟨482,484,105,0⟩,⟨484,487,104,0⟩,⟨487,489,103,0⟩,⟨489,491,102,0⟩,⟨491,493,101,0⟩,⟨493,495,100,0⟩,⟨495,497,99,0⟩,⟨497,499,98,0⟩,⟨499,502,97,0⟩,⟨502,504,96,0⟩,⟨504,507,95,0⟩,⟨507,509,94,0⟩,⟨509,511,93,0⟩,⟨511,513,92,0⟩,⟨513,516,91,0⟩,⟨516,519,90,0⟩,⟨519,521,89,0⟩,⟨521,524,88,0⟩,⟨524,527,87,0⟩,⟨527,529,86,0⟩,⟨529,532,85,0⟩,⟨532,535,84,0⟩,⟨535,538,83,0⟩,⟨538,541,82,0⟩,⟨541,543,81,0⟩,⟨543,547,80,0⟩,⟨547,549,79,0⟩,⟨549,553,78,0⟩,⟨553,556,77,0⟩,⟨556,559,76,0⟩,⟨559,563,75,0⟩,⟨563,566,74,0⟩,⟨566,569,73,0⟩,⟨569,573,72,0⟩,⟨573,576,71,0⟩,⟨576,580,70,0⟩,⟨580,584,69,0⟩,⟨584,587,68,0⟩,⟨587,591,67,0⟩,⟨591,595,66,0⟩,⟨595,599,65,0⟩,⟨599,603,64,0⟩,⟨603,608,63,0⟩,⟨608,612,62,0⟩,⟨612,617,61,0⟩,⟨617,621,60,0⟩,⟨621,626,59,0⟩,⟨626,631,58,0⟩,⟨631,635,57,0⟩,⟨635,641,56,0⟩,⟨641,645,55,0⟩,⟨645,651,54,0⟩,⟨651,656,53,0⟩,⟨656,662,52,0⟩,⟨662,667,51,0⟩,⟨667,673,50,0⟩,⟨673,679,49,0⟩,⟨679,686,48,0⟩,⟨686,692,47,0⟩,⟨692,699,46,0⟩,⟨699,706,45,0⟩,⟨706,713,44,0⟩,⟨713,720,43,0⟩,⟨720,728,42,0⟩,⟨728,735,41,0⟩,⟨735,744,40,0⟩,⟨744,752,39,0⟩,⟨752,761,38,0⟩,⟨761,770,37,0⟩,⟨770,779,36,0⟩,⟨779,789,35,0⟩,⟨789,799,34,0⟩,⟨799,810,33,0⟩,⟨810,821,32,0⟩,⟨821,833,31,0⟩,⟨833,845,30,0⟩,⟨845,858,29,0⟩,⟨858,871,28,0⟩,⟨871,886,27,0⟩,⟨886,901,26,0⟩,⟨901,917,25,0⟩,⟨917,933,24,0⟩,⟨933,951,23,0⟩,⟨951,970,22,0⟩,⟨970,991,21,0⟩,⟨991,1012,20,0⟩,⟨1012,1035,19,0⟩,⟨1035,1061,18,0⟩,⟨1061,1088,17,0⟩,⟨1088,1117,16,0⟩,⟨1117,1150,15,0⟩,⟨1150,1186,14,0⟩,⟨1186,1245,13,0⟩,⟨1245,1313,12,0⟩,⟨1313,1391,11,0⟩,⟨1391,1483,10,0⟩,⟨1483,1590,9,0⟩,⟨1590,1720,8,0⟩,⟨1720,1881,7,0⟩,⟨1881,2084,6,0⟩,⟨2084,2353,5,0⟩,⟨2353,2731,4,0⟩,⟨2731,3308,3,0⟩,⟨3308,4335,2,0⟩,⟨4335,6881,1,0⟩,⟨6881,10923,0,0⟩] :=
  join b101_278_417 b101_417_557

theorem b101_0_557 : Done 2 34 [⟨0,1,1368549052,1553043⟩,⟨1,2,36608156,694542⟩,⟨2,3,17170770,586995⟩,⟨3,4,6210503,468260⟩,⟨4,5,4264693,430736⟩,⟨5,6,2332116,376668⟩,⟨6,7,1815786,356292⟩,⟨7,8,1181334,323831⟩,⟨8,9,979253,310608⟩,⟨9,10,701237,288392⟩,⟨10,11,603526,278934⟩,⟨11,12,459311,262512⟩,⟨12,13,405327,255318⟩,⟨13,14,321733,242544⟩,⟨14,15,289038,236836⟩,⟨15,16,236613,226534⟩,⟨16,17,215436,221863⟩,⟨17,18,180567,213326⟩,⟨18,19,166128,0⟩,⟨19,20,141854,0⟩,⟨20,21,131603,0⟩,⟨21,22,114078,0⟩,⟨22,23,106559,0⟩,⟨23,24,93525,0⟩,⟨24,25,87858,0⟩,⟨25,26,77921,0⟩,⟨26,27,73552,0⟩,⟨27,28,65816,0⟩,⟨28,29,62383,0⟩,⟨29,30,56251,0⟩,⟨30,31,53507,0⟩,⟨31,32,48571,0⟩,⟨32,33,46347,0⟩,⟨33,34,42319,0⟩,⟨34,35,40492,0⟩,⟨35,36,37166,0⟩,⟨36,37,35649,0⟩,⟨37,38,32872,0⟩,⟨38,39,31600,0⟩,⟨39,40,29260,0⟩,⟨40,41,28183,0⟩,⟨41,42,26194,0⟩,⟨42,43,25275,0⟩,⟨43,44,23572,0⟩,⟨44,45,22782,0⟩,⟨45,46,21312,0⟩,⟨46,47,20628,0⟩,⟨47,48,19353,0⟩,⟨48,49,18757,0⟩,⟨49,50,17643,0⟩,⟨50,51,17122,0⟩,⟨51,52,16144,0⟩,⟨52,53,15685,0⟩,⟨53,54,14821,0⟩,⟨54,55,14415,0⟩,⟨55,56,13650,0⟩,⟨56,57,13289,0⟩,⟨57,58,12608,0⟩,⟨58,59,12286,0⟩,⟨59,60,11677,0⟩,⟨60,61,11388,0⟩,⟨61,62,10842,0⟩,⟨62,63,10583,0⟩,⟨63,64,10091,0⟩,⟨64,65,9857,0⟩,⟨65,66,9412,0⟩,⟨66,67,9201,0⟩,⟨67,68,8798,0⟩,⟨68,69,8606,0⟩,⟨69,70,8240,0⟩,⟨70,71,8065,0⟩,⟨71,72,7731,0⟩,⟨72,73,7572,0⟩,⟨73,74,7267,0⟩,⟨74,75,7121,0⟩,⟨75,76,6842,0⟩,⟨76,77,6708,0⟩,⟨77,78,6452,0⟩,⟨78,79,6329,0⟩,⟨79,80,6093,0⟩,⟨80,81,5980,0⟩,⟨81,82,5762,0⟩,⟨82,83,5658,0⟩,⟨83,84,5457,0⟩,⟨84,85,5360,0⟩,⟨85,86,5175,0⟩,⟨86,87,5085,0⟩,⟨87,88,4913,0⟩,⟨88,89,4830,0⟩,⟨89,90,4670,0⟩,⟨90,91,4592,0⟩,⟨91,92,4443,0⟩,⟨92,93,4372,0⟩,⟨93,94,4233,0⟩,⟨94,95,4166,0⟩,⟨95,96,4036,0⟩,⟨96,97,3974,0⟩,⟨97,98,3853,0⟩,⟨98,99,3794,0⟩,⟨99,100,3681,0⟩,⟨100,101,3626,0⟩,⟨101,102,3520,0⟩,⟨102,103,3468,0⟩,⟨103,104,3369,0⟩,⟨104,105,3321,0⟩,⟨105,106,3227,0⟩,⟨106,107,3182,0⟩,⟨107,108,3094,0⟩,⟨108,109,3051,0⟩,⟨109,110,2968,0⟩,⟨110,111,2928,0⟩,⟨111,112,2850,0⟩,⟨112,113,2812,0⟩,⟨113,114,2738,0⟩,⟨114,115,2703,0⟩,⟨115,116,2633,0⟩,⟨116,117,2599,0⟩,⟨117,118,2533,0⟩,⟨118,119,2501,0⟩,⟨119,120,2439,0⟩,⟨120,121,2409,0⟩,⟨121,122,2350,0⟩,⟨122,123,2321,0⟩,⟨123,124,2265,0⟩,⟨124,125,2238,0⟩,⟨125,126,2185,0⟩,⟨126,127,2159,0⟩,⟨127,128,2108,0⟩,⟨128,129,2084,0⟩,⟨129,130,2036,0⟩,⟨130,131,2013,0⟩,⟨131,132,1967,0⟩,⟨132,133,1945,0⟩,⟨133,134,1901,0⟩,⟨134,135,1880,0⟩,⟨135,136,1839,0⟩,⟨136,137,1819,0⟩,⟨137,138,1779,0⟩,⟨138,139,1760,0⟩,⟨139,140,1722,0⟩,⟨140,141,1704,0⟩,⟨141,142,1668,0⟩,⟨142,143,1651,0⟩,⟨143,144,1616,0⟩,⟨144,145,1600,0⟩,⟨145,146,1567,0⟩,⟨146,147,1551,0⟩,⟨147,148,1520,0⟩,⟨148,149,1504,0⟩,⟨149,150,1474,0⟩,⟨150,151,1460,0⟩,⟨151,152,1431,0⟩,⟨152,153,1417,0⟩,⟨153,154,1389,0⟩,⟨154,155,1376,0⟩,⟨155,156,1349,0⟩,⟨156,157,1336,0⟩,⟨157,158,1311,0⟩,⟨158,159,1299,0⟩,⟨159,160,1274,0⟩,⟨160,161,1263,0⟩,⟨161,162,1239,0⟩,⟨162,163,1228,0⟩,⟨163,164,1205,0⟩,⟨164,165,1194,0⟩,⟨165,166,1173,0⟩,⟨166,167,1162,0⟩,⟨167,168,1142,0⟩,⟨168,169,1132,0⟩,⟨169,170,1112,0⟩,⟨170,171,1102,0⟩,⟨171,172,1083,0⟩,⟨172,173,1073,0⟩,⟨173,174,1055,0⟩,⟨174,175,1046,0⟩,⟨175,176,1028,0⟩,⟨176,177,1019,0⟩,⟨177,178,1002,0⟩,⟨178,179,994,0⟩,⟨179,180,977,0⟩,⟨180,181,969,0⟩,⟨181,182,953,0⟩,⟨182,183,945,0⟩,⟨183,184,930,0⟩,⟨184,185,922,0⟩,⟨185,186,908,0⟩,⟨186,187,900,0⟩,⟨187,188,886,0⟩,⟨188,189,879,0⟩,⟨189,190,865,0⟩,⟨190,191,858,0⟩,⟨191,192,845,0⟩,⟨192,193,838,0⟩,⟨193,194,825,0⟩,⟨194,195,819,0⟩,⟨195,196,806,0⟩,⟨196,197,800,0⟩,⟨197,198,788,0⟩,⟨198,199,782,0⟩,⟨199,200,770,0⟩,⟨200,201,765,0⟩,⟨201,202,753,0⟩,⟨202,203,748,0⟩,⟨203,204,737,0⟩,⟨204,205,731,0⟩,⟨205,206,721,0⟩,⟨206,207,716,0⟩,⟨207,208,705,0⟩,⟨208,209,700,0⟩,⟨209,210,690,0⟩,⟨210,211,685,0⟩,⟨211,212,676,0⟩,⟨212,213,671,0⟩,⟨213,214,661,0⟩,⟨214,215,657,0⟩,⟨215,216,648,0⟩,⟨216,217,643,0⟩,⟨217,218,634,0⟩,⟨218,219,630,0⟩,⟨219,220,621,0⟩,⟨220,221,617,0⟩,⟨221,222,609,0⟩,⟨222,223,605,0⟩,⟨223,224,597,0⟩,⟨224,225,593,0⟩,⟨225,226,585,0⟩,⟨226,227,581,0⟩,⟨227,228,573,0⟩,⟨228,229,570,0⟩,⟨229,230,562,0⟩,⟨230,231,559,0⟩,⟨231,232,551,0⟩,⟨232,233,548,0⟩,⟨233,234,541,0⟩,⟨234,235,537,0⟩,⟨235,236,530,0⟩,⟨236,237,527,0⟩,⟨237,238,520,0⟩,⟨238,239,517,0⟩,⟨239,240,511,0⟩,⟨240,241,508,0⟩,⟨241,242,501,0⟩,⟨242,243,498,0⟩,⟨243,244,492,0⟩,⟨244,245,489,0⟩,⟨245,246,483,0⟩,⟨246,247,480,0⟩,⟨247,248,474,0⟩,⟨248,249,471,0⟩,⟨249,250,466,0⟩,⟨250,251,463,0⟩,⟨251,252,458,0⟩,⟨252,253,455,0⟩,⟨253,254,449,0⟩,⟨254,255,447,0⟩,⟨255,256,442,0⟩,⟨256,257,439,0⟩,⟨257,258,434,0⟩,⟨258,259,431,0⟩,⟨259,260,426,0⟩,⟨260,261,424,0⟩,⟨261,262,419,0⟩,⟨262,263,417,0⟩,⟨263,264,412,0⟩,⟨264,265,410,0⟩,⟨265,266,405,0⟩,⟨266,267,403,0⟩,⟨267,268,398,0⟩,⟨268,269,396,0⟩,⟨269,270,392,0⟩,⟨270,271,389,0⟩,⟨271,272,385,0⟩,⟨272,273,383,0⟩,⟨273,274,379,0⟩,⟨274,275,377,0⟩,⟨275,276,373,0⟩,⟨276,277,371,0⟩,⟨277,278,367,0⟩,⟨278,279,365,0⟩,⟨279,280,361,0⟩,⟨280,281,359,0⟩,⟨281,282,355,0⟩,⟨282,283,353,0⟩,⟨283,284,349,0⟩,⟨284,285,348,0⟩,⟨285,286,344,0⟩,⟨286,287,342,0⟩,⟨287,288,339,0⟩,⟨288,289,337,0⟩,⟨289,290,333,0⟩,⟨290,291,332,0⟩,⟨291,292,328,0⟩,⟨292,293,326,0⟩,⟨293,294,323,0⟩,⟨294,295,321,0⟩,⟨295,296,318,0⟩,⟨296,297,317,0⟩,⟨297,298,313,0⟩,⟨298,299,312,0⟩,⟨299,300,309,0⟩,⟨300,301,307,0⟩,⟨301,302,304,0⟩,⟨302,303,303,0⟩,⟨303,304,300,0⟩,⟨304,305,298,0⟩,⟨305,306,295,0⟩,⟨306,307,294,0⟩,⟨307,308,291,0⟩,⟨308,309,290,0⟩,⟨309,310,287,0⟩,⟨310,311,285,0⟩,⟨311,312,283,0⟩,⟨312,313,281,0⟩,⟨313,314,279,0⟩,⟨314,315,277,0⟩,⟨315,316,275,0⟩,⟨316,317,273,0⟩,⟨317,318,271,0⟩,⟨318,319,269,0⟩,⟨319,320,267,0⟩,⟨320,321,266,0⟩,⟨321,322,263,0⟩,⟨322,323,262,0⟩,⟨323,324,260,0⟩,⟨324,325,258,0⟩,⟨325,326,256,0⟩,⟨326,327,255,0⟩,⟨327,328,252,0⟩,⟨328,329,251,0⟩,⟨329,330,249,0⟩,⟨330,331,248,0⟩,⟨331,332,246,0⟩,⟨332,333,245,0⟩,⟨333,334,242,0⟩,⟨334,335,241,0⟩,⟨335,336,239,0⟩,⟨336,337,238,0⟩,⟨337,338,236,0⟩,⟨338,339,235,0⟩,⟨339,340,233,0⟩,⟨340,341,232,0⟩,⟨341,342,230,0⟩,⟨342,343,229,0⟩,⟨343,344,227,0⟩,⟨344,345,226,0⟩,⟨345,346,224,0⟩,⟨346,347,223,0⟩,⟨347,348,221,0⟩,⟨348,349,220,0⟩,⟨349,350,218,0⟩,⟨350,351,217,0⟩,⟨351,352,215,0⟩,⟨352,353,214,0⟩,⟨353,354,213,0⟩,⟨354,355,212,0⟩,⟨355,356,210,0⟩,⟨356,357,209,0⟩,⟨357,358,207,0⟩,⟨358,359,206,0⟩,⟨359,360,205,0⟩,⟨360,361,204,0⟩,⟨361,362,202,0⟩,⟨362,363,201,0⟩,⟨363,364,200,0⟩,⟨364,365,199,0⟩,⟨365,366,197,0⟩,⟨366,367,196,0⟩,⟨367,368,195,0⟩,⟨368,369,194,0⟩,⟨369,371,192,0⟩,⟨371,372,190,0⟩,⟨372,373,189,0⟩,⟨373,374,188,0⟩,⟨374,375,187,0⟩,⟨375,377,185,0⟩,⟨377,379,183,0⟩,⟨379,380,181,0⟩,⟨380,381,180,0⟩,⟨381,382,179,0⟩,⟨382,383,178,0⟩,⟨383,384,177,0⟩,⟨384,385,176,0⟩,⟨385,386,175,0⟩,⟨386,387,174,0⟩,⟨387,388,173,0⟩,⟨388,389,172,0⟩,⟨389,390,171,0⟩,⟨390,391,170,0⟩,⟨391,392,169,0⟩,⟨392,393,168,0⟩,⟨393,394,167,0⟩,⟨394,395,166,0⟩,⟨395,396,165,0⟩,⟨396,397,164,0⟩,⟨397,398,163,0⟩,⟨398,399,162,0⟩,⟨399,401,161,0⟩,⟨401,403,159,0⟩,⟨403,404,158,0⟩,⟨404,405,157,0⟩,⟨405,406,156,0⟩,⟨406,407,155,0⟩,⟨407,409,154,0⟩,⟨409,410,153,0⟩,⟨410,411,152,0⟩,⟨411,412,151,0⟩,⟨412,413,150,0⟩,⟨413,415,149,0⟩,⟨415,416,148,0⟩,⟨416,417,147,0⟩,⟨417,418,146,0⟩,⟨418,419,145,0⟩,⟨419,421,144,0⟩,⟨421,422,143,0⟩,⟨422,423,142,0⟩,⟨423,425,141,0⟩,⟨425,426,140,0⟩,⟨426,427,139,0⟩,⟨427,429,138,0⟩,⟨429,430,137,0⟩,⟨430,432,136,0⟩,⟨432,433,135,0⟩,⟨433,435,134,0⟩,⟨435,436,133,0⟩,⟨436,437,132,0⟩,⟨437,439,131,0⟩,⟨439,441,130,0⟩,⟨441,442,129,0⟩,⟨442,443,128,0⟩,⟨443,445,127,0⟩,⟨445,447,126,0⟩,⟨447,448,125,0⟩,⟨448,450,124,0⟩,⟨450,451,123,0⟩,⟨451,453,122,0⟩,⟨453,455,121,0⟩,⟨455,457,120,0⟩,⟨457,458,119,0⟩,⟨458,460,118,0⟩,⟨460,461,117,0⟩,⟨461,463,116,0⟩,⟨463,465,115,0⟩,⟨465,467,114,0⟩,⟨467,469,113,0⟩,⟨469,471,112,0⟩,⟨471,473,111,0⟩,⟨473,475,110,0⟩,⟨475,477,109,0⟩,⟨477,478,108,0⟩,⟨478,480,107,0⟩,⟨480,482,106,0⟩,⟨482,484,105,0⟩,⟨484,487,104,0⟩,⟨487,489,103,0⟩,⟨489,491,102,0⟩,⟨491,493,101,0⟩,⟨493,495,100,0⟩,⟨495,497,99,0⟩,⟨497,499,98,0⟩,⟨499,502,97,0⟩,⟨502,504,96,0⟩,⟨504,507,95,0⟩,⟨507,509,94,0⟩,⟨509,511,93,0⟩,⟨511,513,92,0⟩,⟨513,516,91,0⟩,⟨516,519,90,0⟩,⟨519,521,89,0⟩,⟨521,524,88,0⟩,⟨524,527,87,0⟩,⟨527,529,86,0⟩,⟨529,532,85,0⟩,⟨532,535,84,0⟩,⟨535,538,83,0⟩,⟨538,541,82,0⟩,⟨541,543,81,0⟩,⟨543,547,80,0⟩,⟨547,549,79,0⟩,⟨549,553,78,0⟩,⟨553,556,77,0⟩,⟨556,559,76,0⟩,⟨559,563,75,0⟩,⟨563,566,74,0⟩,⟨566,569,73,0⟩,⟨569,573,72,0⟩,⟨573,576,71,0⟩,⟨576,580,70,0⟩,⟨580,584,69,0⟩,⟨584,587,68,0⟩,⟨587,591,67,0⟩,⟨591,595,66,0⟩,⟨595,599,65,0⟩,⟨599,603,64,0⟩,⟨603,608,63,0⟩,⟨608,612,62,0⟩,⟨612,617,61,0⟩,⟨617,621,60,0⟩,⟨621,626,59,0⟩,⟨626,631,58,0⟩,⟨631,635,57,0⟩,⟨635,641,56,0⟩,⟨641,645,55,0⟩,⟨645,651,54,0⟩,⟨651,656,53,0⟩,⟨656,662,52,0⟩,⟨662,667,51,0⟩,⟨667,673,50,0⟩,⟨673,679,49,0⟩,⟨679,686,48,0⟩,⟨686,692,47,0⟩,⟨692,699,46,0⟩,⟨699,706,45,0⟩,⟨706,713,44,0⟩,⟨713,720,43,0⟩,⟨720,728,42,0⟩,⟨728,735,41,0⟩,⟨735,744,40,0⟩,⟨744,752,39,0⟩,⟨752,761,38,0⟩,⟨761,770,37,0⟩,⟨770,779,36,0⟩,⟨779,789,35,0⟩,⟨789,799,34,0⟩,⟨799,810,33,0⟩,⟨810,821,32,0⟩,⟨821,833,31,0⟩,⟨833,845,30,0⟩,⟨845,858,29,0⟩,⟨858,871,28,0⟩,⟨871,886,27,0⟩,⟨886,901,26,0⟩,⟨901,917,25,0⟩,⟨917,933,24,0⟩,⟨933,951,23,0⟩,⟨951,970,22,0⟩,⟨970,991,21,0⟩,⟨991,1012,20,0⟩,⟨1012,1035,19,0⟩,⟨1035,1061,18,0⟩,⟨1061,1088,17,0⟩,⟨1088,1117,16,0⟩,⟨1117,1150,15,0⟩,⟨1150,1186,14,0⟩,⟨1186,1245,13,0⟩,⟨1245,1313,12,0⟩,⟨1313,1391,11,0⟩,⟨1391,1483,10,0⟩,⟨1483,1590,9,0⟩,⟨1590,1720,8,0⟩,⟨1720,1881,7,0⟩,⟨1881,2084,6,0⟩,⟨2084,2353,5,0⟩,⟨2353,2731,4,0⟩,⟨2731,3308,3,0⟩,⟨3308,4335,2,0⟩,⟨4335,6881,1,0⟩,⟨6881,10923,0,0⟩] :=
  join b101_0_278 b101_278_557

theorem done101 : Done plan101.c plan101.mask plan101.tiles :=
  b101_0_557

end Erdos137.Direct
#print axioms Erdos137.Direct.done101
