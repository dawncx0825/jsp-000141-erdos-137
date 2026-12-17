import Erdos137.Direct011Leaf000
import Erdos137.Direct011Leaf001
import Erdos137.Direct011Leaf002
import Erdos137.Direct011Leaf003
import Erdos137.Direct011Leaf004
import Erdos137.Direct011Leaf005
import Erdos137.ClassDirect
import Erdos137.ClassPlans

namespace Erdos137.Direct
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 30000000
theorem b011_0_1 : Done 3 34 [⟨0,1,368609688,741455⟩] :=
  skip (by decide +kernel)

theorem b011_1_2 : Done 3 34 [⟨1,2,9860166,331588⟩] :=
  skip (by decide +kernel)

theorem b011_0_2 : Done 3 34 [⟨0,1,368609688,741455⟩,⟨1,2,9860166,331588⟩] :=
  join b011_0_1 b011_1_2

theorem b011_2_3 : Done 3 34 [⟨2,3,4624834,280243⟩] :=
  skip (by decide +kernel)

theorem b011_3_4 : Done 3 34 [⟨3,4,1672758,223557⟩] :=
  skip (by decide +kernel)

theorem b011_4_5 : Done 3 34 [⟨4,5,1148667,205642⟩] :=
  skip (by decide +kernel)

theorem b011_3_5 : Done 3 34 [⟨3,4,1672758,223557⟩,⟨4,5,1148667,205642⟩] :=
  join b011_3_4 b011_4_5

theorem b011_2_5 : Done 3 34 [⟨2,3,4624834,280243⟩,⟨3,4,1672758,223557⟩,⟨4,5,1148667,205642⟩] :=
  join b011_2_3 b011_3_5

theorem b011_0_5 : Done 3 34 [⟨0,1,368609688,741455⟩,⟨1,2,9860166,331588⟩,⟨2,3,4624834,280243⟩,⟨3,4,1672758,223557⟩,⟨4,5,1148667,205642⟩] :=
  join b011_0_2 b011_2_5

theorem b011_5_6 : Done 3 34 [⟨5,6,628140,179829⟩] :=
  skip (by decide +kernel)

theorem b011_6_7 : Done 3 34 [⟨6,7,489070,170101⟩] :=
  skip (by decide +kernel)

theorem b011_7_8 : Done 3 34 [⟨7,8,318184,154603⟩] :=
  skip (by decide +kernel)

theorem b011_6_8 : Done 3 34 [⟨6,7,489070,170101⟩,⟨7,8,318184,154603⟩] :=
  join b011_6_7 b011_7_8

theorem b011_5_8 : Done 3 34 [⟨5,6,628140,179829⟩,⟨6,7,489070,170101⟩,⟨7,8,318184,154603⟩] :=
  join b011_5_6 b011_6_8

theorem b011_8_9 : Done 3 34 [⟨8,9,263755,148290⟩] :=
  skip (by decide +kernel)

theorem b011_9_10 : Done 3 34 [⟨9,10,188873,137684⟩] :=
  skip (by decide +kernel)

theorem b011_10_11 : Done 3 34 [⟨10,11,162555,133168⟩] :=
  skip (by decide +kernel)

theorem b011_9_11 : Done 3 34 [⟨9,10,188873,137684⟩,⟨10,11,162555,133168⟩] :=
  join b011_9_10 b011_10_11

theorem b011_8_11 : Done 3 34 [⟨8,9,263755,148290⟩,⟨9,10,188873,137684⟩,⟨10,11,162555,133168⟩] :=
  join b011_8_9 b011_9_11

theorem b011_5_11 : Done 3 34 [⟨5,6,628140,179829⟩,⟨6,7,489070,170101⟩,⟨7,8,318184,154603⟩,⟨8,9,263755,148290⟩,⟨9,10,188873,137684⟩,⟨10,11,162555,133168⟩] :=
  join b011_5_8 b011_8_11

theorem b011_0_11 : Done 3 34 [⟨0,1,368609688,741455⟩,⟨1,2,9860166,331588⟩,⟨2,3,4624834,280243⟩,⟨3,4,1672758,223557⟩,⟨4,5,1148667,205642⟩,⟨5,6,628140,179829⟩,⟨6,7,489070,170101⟩,⟨7,8,318184,154603⟩,⟨8,9,263755,148290⟩,⟨9,10,188873,137684⟩,⟨10,11,162555,133168⟩] :=
  join b011_0_5 b011_5_11

theorem b011_11_12 : Done 3 34 [⟨11,12,123712,125328⟩] :=
  skip (by decide +kernel)

theorem b011_12_13 : Done 3 34 [⟨12,13,109172,121894⟩] :=
  skip (by decide +kernel)

theorem j011_23 : Rect 3 34 13 14 1 2709 :=
  horiz r011_0 r011_1

theorem j011_24 : Rect 3 34 13 14 2709 5417 :=
  horiz r011_2 r011_3

theorem j011_25 : Rect 3 34 13 14 1 5417 :=
  horiz j011_23 j011_24

theorem j011_26 : Rect 3 34 13 14 5417 8125 :=
  horiz r011_4 r011_5

theorem j011_27 : Rect 3 34 13 14 8125 10833 :=
  horiz r011_6 r011_7

theorem j011_28 : Rect 3 34 13 14 5417 10833 :=
  horiz j011_26 j011_27

theorem j011_29 : Rect 3 34 13 14 1 10833 :=
  horiz j011_25 j011_28

theorem j011_30 : Rect 3 34 13 14 10833 13541 :=
  horiz r011_8 r011_9

theorem j011_31 : Rect 3 34 13 14 13541 16249 :=
  horiz r011_10 r011_11

theorem j011_32 : Rect 3 34 13 14 10833 16249 :=
  horiz j011_30 j011_31

theorem j011_33 : Rect 3 34 13 14 16249 18957 :=
  horiz r011_12 r011_13

theorem j011_34 : Rect 3 34 13 14 18957 21665 :=
  horiz r011_14 r011_15

theorem j011_35 : Rect 3 34 13 14 16249 21665 :=
  horiz j011_33 j011_34

theorem j011_36 : Rect 3 34 13 14 10833 21665 :=
  horiz j011_32 j011_35

theorem j011_37 : Rect 3 34 13 14 1 21665 :=
  horiz j011_29 j011_36

theorem j011_38 : Rect 3 34 13 14 21665 24373 :=
  horiz r011_16 r011_17

theorem j011_39 : Rect 3 34 13 14 24373 27081 :=
  horiz r011_18 r011_19

theorem j011_40 : Rect 3 34 13 14 21665 27081 :=
  horiz j011_38 j011_39

theorem j011_41 : Rect 3 34 13 14 27081 29789 :=
  horiz r011_20 r011_21

theorem j011_42 : Rect 3 34 13 14 29789 32497 :=
  horiz r011_22 r011_23

theorem j011_43 : Rect 3 34 13 14 27081 32497 :=
  horiz j011_41 j011_42

theorem j011_44 : Rect 3 34 13 14 21665 32497 :=
  horiz j011_40 j011_43

theorem j011_45 : Rect 3 34 13 14 32497 35205 :=
  horiz r011_24 r011_25

theorem j011_46 : Rect 3 34 13 14 35205 37913 :=
  horiz r011_26 r011_27

theorem j011_47 : Rect 3 34 13 14 32497 37913 :=
  horiz j011_45 j011_46

theorem j011_48 : Rect 3 34 13 14 37913 40621 :=
  horiz r011_28 r011_29

theorem j011_49 : Rect 3 34 13 14 40621 43329 :=
  horiz r011_30 r011_31

theorem j011_50 : Rect 3 34 13 14 37913 43329 :=
  horiz j011_48 j011_49

theorem j011_51 : Rect 3 34 13 14 32497 43329 :=
  horiz j011_47 j011_50

theorem j011_52 : Rect 3 34 13 14 21665 43329 :=
  horiz j011_44 j011_51

theorem j011_53 : Rect 3 34 13 14 1 43329 :=
  horiz j011_37 j011_52

theorem j011_54 : Rect 3 34 13 14 43329 46037 :=
  horiz r011_32 r011_33

theorem j011_55 : Rect 3 34 13 14 46037 48745 :=
  horiz r011_34 r011_35

theorem j011_56 : Rect 3 34 13 14 43329 48745 :=
  horiz j011_54 j011_55

theorem j011_57 : Rect 3 34 13 14 48745 51453 :=
  horiz r011_36 r011_37

theorem j011_58 : Rect 3 34 13 14 51453 54161 :=
  horiz r011_38 r011_39

theorem j011_59 : Rect 3 34 13 14 48745 54161 :=
  horiz j011_57 j011_58

theorem j011_60 : Rect 3 34 13 14 43329 54161 :=
  horiz j011_56 j011_59

theorem j011_61 : Rect 3 34 13 14 54161 56869 :=
  horiz r011_40 r011_41

theorem j011_62 : Rect 3 34 13 14 56869 59577 :=
  horiz r011_42 r011_43

theorem j011_63 : Rect 3 34 13 14 54161 59577 :=
  horiz j011_61 j011_62

theorem j011_64 : Rect 3 34 13 14 59577 62285 :=
  horiz r011_44 r011_45

theorem j011_65 : Rect 3 34 13 14 62285 64993 :=
  horiz r011_46 r011_47

theorem j011_66 : Rect 3 34 13 14 59577 64993 :=
  horiz j011_64 j011_65

theorem j011_67 : Rect 3 34 13 14 54161 64993 :=
  horiz j011_63 j011_66

theorem j011_68 : Rect 3 34 13 14 43329 64993 :=
  horiz j011_60 j011_67

theorem j011_69 : Rect 3 34 13 14 64993 67701 :=
  horiz r011_48 r011_49

theorem j011_70 : Rect 3 34 13 14 67701 70409 :=
  horiz r011_50 r011_51

theorem j011_71 : Rect 3 34 13 14 64993 70409 :=
  horiz j011_69 j011_70

theorem j011_72 : Rect 3 34 13 14 70409 73117 :=
  horiz r011_52 r011_53

theorem j011_73 : Rect 3 34 13 14 73117 75825 :=
  horiz r011_54 r011_55

theorem j011_74 : Rect 3 34 13 14 70409 75825 :=
  horiz j011_72 j011_73

theorem j011_75 : Rect 3 34 13 14 64993 75825 :=
  horiz j011_71 j011_74

theorem j011_76 : Rect 3 34 13 14 75825 78533 :=
  horiz r011_56 r011_57

theorem j011_77 : Rect 3 34 13 14 78533 81241 :=
  horiz r011_58 r011_59

theorem j011_78 : Rect 3 34 13 14 75825 81241 :=
  horiz j011_76 j011_77

theorem j011_79 : Rect 3 34 13 14 81241 83949 :=
  horiz r011_60 r011_61

theorem j011_80 : Rect 3 34 13 14 83949 86657 :=
  horiz r011_62 r011_63

theorem j011_81 : Rect 3 34 13 14 81241 86657 :=
  horiz j011_79 j011_80

theorem j011_82 : Rect 3 34 13 14 75825 86657 :=
  horiz j011_78 j011_81

theorem j011_83 : Rect 3 34 13 14 64993 86657 :=
  horiz j011_75 j011_82

theorem j011_84 : Rect 3 34 13 14 43329 86657 :=
  horiz j011_68 j011_83

theorem j011_85 : Rect 3 34 13 14 1 86657 :=
  horiz j011_53 j011_84

theorem b011_13_14 : Done 3 34 [⟨13,14,86656,0⟩] :=
  one (R := 86656) j011_85

theorem b011_12_14 : Done 3 34 [⟨12,13,109172,121894⟩,⟨13,14,86656,0⟩] :=
  join b011_12_13 b011_13_14

theorem b011_11_14 : Done 3 34 [⟨11,12,123712,125328⟩,⟨12,13,109172,121894⟩,⟨13,14,86656,0⟩] :=
  join b011_11_12 b011_12_14

theorem j011_89 : Rect 3 34 14 15 1 2433 :=
  horiz r011_64 r011_65

theorem j011_90 : Rect 3 34 14 15 2433 4866 :=
  horiz r011_66 r011_67

theorem j011_91 : Rect 3 34 14 15 1 4866 :=
  horiz j011_89 j011_90

theorem j011_92 : Rect 3 34 14 15 4866 7299 :=
  horiz r011_68 r011_69

theorem j011_93 : Rect 3 34 14 15 7299 9732 :=
  horiz r011_70 r011_71

theorem j011_94 : Rect 3 34 14 15 4866 9732 :=
  horiz j011_92 j011_93

theorem j011_95 : Rect 3 34 14 15 1 9732 :=
  horiz j011_91 j011_94

theorem j011_96 : Rect 3 34 14 15 9732 12164 :=
  horiz r011_72 r011_73

theorem j011_97 : Rect 3 34 14 15 12164 14597 :=
  horiz r011_74 r011_75

theorem j011_98 : Rect 3 34 14 15 9732 14597 :=
  horiz j011_96 j011_97

theorem j011_99 : Rect 3 34 14 15 14597 17030 :=
  horiz r011_76 r011_77

theorem j011_100 : Rect 3 34 14 15 17030 19463 :=
  horiz r011_78 r011_79

theorem j011_101 : Rect 3 34 14 15 14597 19463 :=
  horiz j011_99 j011_100

theorem j011_102 : Rect 3 34 14 15 9732 19463 :=
  horiz j011_98 j011_101

theorem j011_103 : Rect 3 34 14 15 1 19463 :=
  horiz j011_95 j011_102

theorem j011_104 : Rect 3 34 14 15 19463 21895 :=
  horiz r011_80 r011_81

theorem j011_105 : Rect 3 34 14 15 21895 24328 :=
  horiz r011_82 r011_83

theorem j011_106 : Rect 3 34 14 15 19463 24328 :=
  horiz j011_104 j011_105

theorem j011_107 : Rect 3 34 14 15 24328 26761 :=
  horiz r011_84 r011_85

theorem j011_108 : Rect 3 34 14 15 26761 29194 :=
  horiz r011_86 r011_87

theorem j011_109 : Rect 3 34 14 15 24328 29194 :=
  horiz j011_107 j011_108

theorem j011_110 : Rect 3 34 14 15 19463 29194 :=
  horiz j011_106 j011_109

theorem j011_111 : Rect 3 34 14 15 29194 31627 :=
  horiz r011_88 r011_89

theorem j011_112 : Rect 3 34 14 15 31627 34060 :=
  horiz r011_90 r011_91

theorem j011_113 : Rect 3 34 14 15 29194 34060 :=
  horiz j011_111 j011_112

theorem j011_114 : Rect 3 34 14 15 34060 36493 :=
  horiz r011_92 r011_93

theorem j011_115 : Rect 3 34 14 15 36493 38926 :=
  horiz r011_94 r011_95

theorem j011_116 : Rect 3 34 14 15 34060 38926 :=
  horiz j011_114 j011_115

theorem j011_117 : Rect 3 34 14 15 29194 38926 :=
  horiz j011_113 j011_116

theorem j011_118 : Rect 3 34 14 15 19463 38926 :=
  horiz j011_110 j011_117

theorem j011_119 : Rect 3 34 14 15 1 38926 :=
  horiz j011_103 j011_118

theorem j011_120 : Rect 3 34 14 15 38926 41358 :=
  horiz r011_96 r011_97

theorem j011_121 : Rect 3 34 14 15 41358 43791 :=
  horiz r011_98 r011_99

theorem j011_122 : Rect 3 34 14 15 38926 43791 :=
  horiz j011_120 j011_121

theorem j011_123 : Rect 3 34 14 15 43791 46224 :=
  horiz r011_100 r011_101

theorem j011_124 : Rect 3 34 14 15 46224 48657 :=
  horiz r011_102 r011_103

theorem j011_125 : Rect 3 34 14 15 43791 48657 :=
  horiz j011_123 j011_124

theorem j011_126 : Rect 3 34 14 15 38926 48657 :=
  horiz j011_122 j011_125

theorem j011_127 : Rect 3 34 14 15 48657 51089 :=
  horiz r011_104 r011_105

theorem j011_128 : Rect 3 34 14 15 51089 53522 :=
  horiz r011_106 r011_107

theorem j011_129 : Rect 3 34 14 15 48657 53522 :=
  horiz j011_127 j011_128

theorem j011_130 : Rect 3 34 14 15 53522 55955 :=
  horiz r011_108 r011_109

theorem j011_131 : Rect 3 34 14 15 55955 58388 :=
  horiz r011_110 r011_111

theorem j011_132 : Rect 3 34 14 15 53522 58388 :=
  horiz j011_130 j011_131

theorem j011_133 : Rect 3 34 14 15 48657 58388 :=
  horiz j011_129 j011_132

theorem j011_134 : Rect 3 34 14 15 38926 58388 :=
  horiz j011_126 j011_133

theorem j011_135 : Rect 3 34 14 15 58388 60820 :=
  horiz r011_112 r011_113

theorem j011_136 : Rect 3 34 14 15 60820 63253 :=
  horiz r011_114 r011_115

theorem j011_137 : Rect 3 34 14 15 58388 63253 :=
  horiz j011_135 j011_136

theorem j011_138 : Rect 3 34 14 15 63253 65686 :=
  horiz r011_116 r011_117

theorem j011_139 : Rect 3 34 14 15 65686 68119 :=
  horiz r011_118 r011_119

theorem j011_140 : Rect 3 34 14 15 63253 68119 :=
  horiz j011_138 j011_139

theorem j011_141 : Rect 3 34 14 15 58388 68119 :=
  horiz j011_137 j011_140

theorem j011_142 : Rect 3 34 14 15 68119 70552 :=
  horiz r011_120 r011_121

theorem j011_143 : Rect 3 34 14 15 70552 72985 :=
  horiz r011_122 r011_123

theorem j011_144 : Rect 3 34 14 15 68119 72985 :=
  horiz j011_142 j011_143

theorem j011_145 : Rect 3 34 14 15 72985 75418 :=
  horiz r011_124 r011_125

theorem j011_146 : Rect 3 34 14 15 75418 77851 :=
  horiz r011_126 r011_127

theorem j011_147 : Rect 3 34 14 15 72985 77851 :=
  horiz j011_145 j011_146

theorem j011_148 : Rect 3 34 14 15 68119 77851 :=
  horiz j011_144 j011_147

theorem j011_149 : Rect 3 34 14 15 58388 77851 :=
  horiz j011_141 j011_148

theorem j011_150 : Rect 3 34 14 15 38926 77851 :=
  horiz j011_134 j011_149

theorem j011_151 : Rect 3 34 14 15 1 77851 :=
  horiz j011_119 j011_150

theorem b011_14_15 : Done 3 34 [⟨14,15,77850,0⟩] :=
  one (R := 77850) j011_151

theorem j011_153 : Rect 3 34 15 16 1 1992 :=
  horiz r011_128 r011_129

theorem j011_154 : Rect 3 34 15 16 1992 3984 :=
  horiz r011_130 r011_131

theorem j011_155 : Rect 3 34 15 16 1 3984 :=
  horiz j011_153 j011_154

theorem j011_156 : Rect 3 34 15 16 3984 5975 :=
  horiz r011_132 r011_133

theorem j011_157 : Rect 3 34 15 16 5975 7967 :=
  horiz r011_134 r011_135

theorem j011_158 : Rect 3 34 15 16 3984 7967 :=
  horiz j011_156 j011_157

theorem j011_159 : Rect 3 34 15 16 1 7967 :=
  horiz j011_155 j011_158

theorem j011_160 : Rect 3 34 15 16 7967 9958 :=
  horiz r011_136 r011_137

theorem j011_161 : Rect 3 34 15 16 9958 11950 :=
  horiz r011_138 r011_139

theorem j011_162 : Rect 3 34 15 16 7967 11950 :=
  horiz j011_160 j011_161

theorem j011_163 : Rect 3 34 15 16 11950 13941 :=
  horiz r011_140 r011_141

theorem j011_164 : Rect 3 34 15 16 13941 15933 :=
  horiz r011_142 r011_143

theorem j011_165 : Rect 3 34 15 16 11950 15933 :=
  horiz j011_163 j011_164

theorem j011_166 : Rect 3 34 15 16 7967 15933 :=
  horiz j011_162 j011_165

theorem j011_167 : Rect 3 34 15 16 1 15933 :=
  horiz j011_159 j011_166

theorem j011_168 : Rect 3 34 15 16 15933 17924 :=
  horiz r011_144 r011_145

theorem j011_169 : Rect 3 34 15 16 17924 19916 :=
  horiz r011_146 r011_147

theorem j011_170 : Rect 3 34 15 16 15933 19916 :=
  horiz j011_168 j011_169

theorem j011_171 : Rect 3 34 15 16 19916 21907 :=
  horiz r011_148 r011_149

theorem j011_172 : Rect 3 34 15 16 21907 23899 :=
  horiz r011_150 r011_151

theorem j011_173 : Rect 3 34 15 16 19916 23899 :=
  horiz j011_171 j011_172

theorem j011_174 : Rect 3 34 15 16 15933 23899 :=
  horiz j011_170 j011_173

theorem j011_175 : Rect 3 34 15 16 23899 25890 :=
  horiz r011_152 r011_153

theorem j011_176 : Rect 3 34 15 16 25890 27882 :=
  horiz r011_154 r011_155

theorem j011_177 : Rect 3 34 15 16 23899 27882 :=
  horiz j011_175 j011_176

theorem j011_178 : Rect 3 34 15 16 27882 29874 :=
  horiz r011_156 r011_157

theorem j011_179 : Rect 3 34 15 16 29874 31866 :=
  horiz r011_158 r011_159

theorem j011_180 : Rect 3 34 15 16 27882 31866 :=
  horiz j011_178 j011_179

theorem j011_181 : Rect 3 34 15 16 23899 31866 :=
  horiz j011_177 j011_180

theorem j011_182 : Rect 3 34 15 16 15933 31866 :=
  horiz j011_174 j011_181

theorem j011_183 : Rect 3 34 15 16 1 31866 :=
  horiz j011_167 j011_182

theorem j011_184 : Rect 3 34 15 16 31866 33857 :=
  horiz r011_160 r011_161

theorem j011_185 : Rect 3 34 15 16 33857 35849 :=
  horiz r011_162 r011_163

theorem j011_186 : Rect 3 34 15 16 31866 35849 :=
  horiz j011_184 j011_185

theorem j011_187 : Rect 3 34 15 16 35849 37840 :=
  horiz r011_164 r011_165

theorem j011_188 : Rect 3 34 15 16 37840 39832 :=
  horiz r011_166 r011_167

theorem j011_189 : Rect 3 34 15 16 35849 39832 :=
  horiz j011_187 j011_188

theorem j011_190 : Rect 3 34 15 16 31866 39832 :=
  horiz j011_186 j011_189

theorem j011_191 : Rect 3 34 15 16 39832 41823 :=
  horiz r011_168 r011_169

theorem j011_192 : Rect 3 34 15 16 41823 43815 :=
  horiz r011_170 r011_171

theorem j011_193 : Rect 3 34 15 16 39832 43815 :=
  horiz j011_191 j011_192

theorem j011_194 : Rect 3 34 15 16 43815 45806 :=
  horiz r011_172 r011_173

theorem j011_195 : Rect 3 34 15 16 45806 47798 :=
  horiz r011_174 r011_175

theorem j011_196 : Rect 3 34 15 16 43815 47798 :=
  horiz j011_194 j011_195

theorem j011_197 : Rect 3 34 15 16 39832 47798 :=
  horiz j011_193 j011_196

theorem j011_198 : Rect 3 34 15 16 31866 47798 :=
  horiz j011_190 j011_197

theorem j011_199 : Rect 3 34 15 16 47798 49789 :=
  horiz r011_176 r011_177

theorem j011_200 : Rect 3 34 15 16 49789 51781 :=
  horiz r011_178 r011_179

theorem j011_201 : Rect 3 34 15 16 47798 51781 :=
  horiz j011_199 j011_200

theorem j011_202 : Rect 3 34 15 16 51781 53772 :=
  horiz r011_180 r011_181

theorem j011_203 : Rect 3 34 15 16 53772 55764 :=
  horiz r011_182 r011_183

theorem j011_204 : Rect 3 34 15 16 51781 55764 :=
  horiz j011_202 j011_203

theorem j011_205 : Rect 3 34 15 16 47798 55764 :=
  horiz j011_201 j011_204

theorem j011_206 : Rect 3 34 15 16 55764 57755 :=
  horiz r011_184 r011_185

theorem j011_207 : Rect 3 34 15 16 57755 59747 :=
  horiz r011_186 r011_187

theorem j011_208 : Rect 3 34 15 16 55764 59747 :=
  horiz j011_206 j011_207

theorem j011_209 : Rect 3 34 15 16 59747 61739 :=
  horiz r011_188 r011_189

theorem j011_210 : Rect 3 34 15 16 61739 63731 :=
  horiz r011_190 r011_191

theorem j011_211 : Rect 3 34 15 16 59747 63731 :=
  horiz j011_209 j011_210

theorem j011_212 : Rect 3 34 15 16 55764 63731 :=
  horiz j011_208 j011_211

theorem j011_213 : Rect 3 34 15 16 47798 63731 :=
  horiz j011_205 j011_212

theorem j011_214 : Rect 3 34 15 16 31866 63731 :=
  horiz j011_198 j011_213

theorem j011_215 : Rect 3 34 15 16 1 63731 :=
  horiz j011_183 j011_214

theorem b011_15_16 : Done 3 34 [⟨15,16,63730,0⟩] :=
  one (R := 63730) j011_215

theorem j011_217 : Rect 3 34 16 17 1 1814 :=
  horiz r011_192 r011_193

theorem j011_218 : Rect 3 34 16 17 1814 3627 :=
  horiz r011_194 r011_195

theorem j011_219 : Rect 3 34 16 17 1 3627 :=
  horiz j011_217 j011_218

theorem j011_220 : Rect 3 34 16 17 3627 5440 :=
  horiz r011_196 r011_197

theorem j011_221 : Rect 3 34 16 17 5440 7254 :=
  horiz r011_198 r011_199

theorem j011_222 : Rect 3 34 16 17 3627 7254 :=
  horiz j011_220 j011_221

theorem j011_223 : Rect 3 34 16 17 1 7254 :=
  horiz j011_219 j011_222

theorem j011_224 : Rect 3 34 16 17 7254 9067 :=
  horiz r011_200 r011_201

theorem j011_225 : Rect 3 34 16 17 9067 10880 :=
  horiz r011_202 r011_203

theorem j011_226 : Rect 3 34 16 17 7254 10880 :=
  horiz j011_224 j011_225

theorem j011_227 : Rect 3 34 16 17 10880 12693 :=
  horiz r011_204 r011_205

theorem j011_228 : Rect 3 34 16 17 12693 14507 :=
  horiz r011_206 r011_207

theorem j011_229 : Rect 3 34 16 17 10880 14507 :=
  horiz j011_227 j011_228

theorem j011_230 : Rect 3 34 16 17 7254 14507 :=
  horiz j011_226 j011_229

theorem j011_231 : Rect 3 34 16 17 1 14507 :=
  horiz j011_223 j011_230

theorem j011_232 : Rect 3 34 16 17 14507 16320 :=
  horiz r011_208 r011_209

theorem j011_233 : Rect 3 34 16 17 16320 18133 :=
  horiz r011_210 r011_211

theorem j011_234 : Rect 3 34 16 17 14507 18133 :=
  horiz j011_232 j011_233

theorem j011_235 : Rect 3 34 16 17 18133 19946 :=
  horiz r011_212 r011_213

theorem j011_236 : Rect 3 34 16 17 19946 21760 :=
  horiz r011_214 r011_215

theorem j011_237 : Rect 3 34 16 17 18133 21760 :=
  horiz j011_235 j011_236

theorem j011_238 : Rect 3 34 16 17 14507 21760 :=
  horiz j011_234 j011_237

theorem j011_239 : Rect 3 34 16 17 21760 23573 :=
  horiz r011_216 r011_217

theorem j011_240 : Rect 3 34 16 17 23573 25387 :=
  horiz r011_218 r011_219

theorem j011_241 : Rect 3 34 16 17 21760 25387 :=
  horiz j011_239 j011_240

theorem j011_242 : Rect 3 34 16 17 25387 27200 :=
  horiz r011_220 r011_221

theorem j011_243 : Rect 3 34 16 17 27200 29014 :=
  horiz r011_222 r011_223

theorem j011_244 : Rect 3 34 16 17 25387 29014 :=
  horiz j011_242 j011_243

theorem j011_245 : Rect 3 34 16 17 21760 29014 :=
  horiz j011_241 j011_244

theorem j011_246 : Rect 3 34 16 17 14507 29014 :=
  horiz j011_238 j011_245

theorem j011_247 : Rect 3 34 16 17 1 29014 :=
  horiz j011_231 j011_246

theorem j011_248 : Rect 3 34 16 17 29014 30827 :=
  horiz r011_224 r011_225

theorem j011_249 : Rect 3 34 16 17 30827 32640 :=
  horiz r011_226 r011_227

theorem j011_250 : Rect 3 34 16 17 29014 32640 :=
  horiz j011_248 j011_249

theorem j011_251 : Rect 3 34 16 17 32640 34453 :=
  horiz r011_228 r011_229

theorem j011_252 : Rect 3 34 16 17 34453 36267 :=
  horiz r011_230 r011_231

theorem j011_253 : Rect 3 34 16 17 32640 36267 :=
  horiz j011_251 j011_252

theorem j011_254 : Rect 3 34 16 17 29014 36267 :=
  horiz j011_250 j011_253

theorem j011_255 : Rect 3 34 16 17 36267 38080 :=
  horiz r011_232 r011_233

theorem j011_256 : Rect 3 34 16 17 38080 39893 :=
  horiz r011_234 r011_235

theorem j011_257 : Rect 3 34 16 17 36267 39893 :=
  horiz j011_255 j011_256

theorem j011_258 : Rect 3 34 16 17 39893 41706 :=
  horiz r011_236 r011_237

theorem j011_259 : Rect 3 34 16 17 41706 43520 :=
  horiz r011_238 r011_239

theorem j011_260 : Rect 3 34 16 17 39893 43520 :=
  horiz j011_258 j011_259

theorem j011_261 : Rect 3 34 16 17 36267 43520 :=
  horiz j011_257 j011_260

theorem j011_262 : Rect 3 34 16 17 29014 43520 :=
  horiz j011_254 j011_261

theorem j011_263 : Rect 3 34 16 17 43520 45333 :=
  horiz r011_240 r011_241

theorem j011_264 : Rect 3 34 16 17 45333 47146 :=
  horiz r011_242 r011_243

theorem j011_265 : Rect 3 34 16 17 43520 47146 :=
  horiz j011_263 j011_264

theorem j011_266 : Rect 3 34 16 17 47146 48959 :=
  horiz r011_244 r011_245

theorem j011_267 : Rect 3 34 16 17 48959 50773 :=
  horiz r011_246 r011_247

theorem j011_268 : Rect 3 34 16 17 47146 50773 :=
  horiz j011_266 j011_267

theorem j011_269 : Rect 3 34 16 17 43520 50773 :=
  horiz j011_265 j011_268

theorem j011_270 : Rect 3 34 16 17 50773 52586 :=
  horiz r011_248 r011_249

theorem j011_271 : Rect 3 34 16 17 52586 54400 :=
  horiz r011_250 r011_251

theorem j011_272 : Rect 3 34 16 17 50773 54400 :=
  horiz j011_270 j011_271

theorem j011_273 : Rect 3 34 16 17 54400 56213 :=
  horiz r011_252 r011_253

theorem j011_274 : Rect 3 34 16 17 56213 58027 :=
  horiz r011_254 r011_255

theorem j011_275 : Rect 3 34 16 17 54400 58027 :=
  horiz j011_273 j011_274

theorem j011_276 : Rect 3 34 16 17 50773 58027 :=
  horiz j011_272 j011_275

theorem j011_277 : Rect 3 34 16 17 43520 58027 :=
  horiz j011_269 j011_276

theorem j011_278 : Rect 3 34 16 17 29014 58027 :=
  horiz j011_262 j011_277

theorem j011_279 : Rect 3 34 16 17 1 58027 :=
  horiz j011_247 j011_278

theorem b011_16_17 : Done 3 34 [⟨16,17,58026,0⟩] :=
  one (R := 58026) j011_279

theorem b011_15_17 : Done 3 34 [⟨15,16,63730,0⟩,⟨16,17,58026,0⟩] :=
  join b011_15_16 b011_16_17

theorem b011_14_17 : Done 3 34 [⟨14,15,77850,0⟩,⟨15,16,63730,0⟩,⟨16,17,58026,0⟩] :=
  join b011_14_15 b011_15_17

theorem b011_11_17 : Done 3 34 [⟨11,12,123712,125328⟩,⟨12,13,109172,121894⟩,⟨13,14,86656,0⟩,⟨14,15,77850,0⟩,⟨15,16,63730,0⟩,⟨16,17,58026,0⟩] :=
  join b011_11_14 b011_14_17

theorem j011_284 : Rect 3 34 17 18 1 3040 :=
  horiz r011_256 r011_257

theorem j011_285 : Rect 3 34 17 18 3040 6080 :=
  horiz r011_258 r011_259

theorem j011_286 : Rect 3 34 17 18 1 6080 :=
  horiz j011_284 j011_285

theorem j011_287 : Rect 3 34 17 18 6080 9119 :=
  horiz r011_260 r011_261

theorem j011_288 : Rect 3 34 17 18 9119 12159 :=
  horiz r011_262 r011_263

theorem j011_289 : Rect 3 34 17 18 6080 12159 :=
  horiz j011_287 j011_288

theorem j011_290 : Rect 3 34 17 18 1 12159 :=
  horiz j011_286 j011_289

theorem j011_291 : Rect 3 34 17 18 12159 15198 :=
  horiz r011_264 r011_265

theorem j011_292 : Rect 3 34 17 18 15198 18238 :=
  horiz r011_266 r011_267

theorem j011_293 : Rect 3 34 17 18 12159 18238 :=
  horiz j011_291 j011_292

theorem j011_294 : Rect 3 34 17 18 18238 21278 :=
  horiz r011_268 r011_269

theorem j011_295 : Rect 3 34 17 18 21278 24318 :=
  horiz r011_270 r011_271

theorem j011_296 : Rect 3 34 17 18 18238 24318 :=
  horiz j011_294 j011_295

theorem j011_297 : Rect 3 34 17 18 12159 24318 :=
  horiz j011_293 j011_296

theorem j011_298 : Rect 3 34 17 18 1 24318 :=
  horiz j011_290 j011_297

theorem j011_299 : Rect 3 34 17 18 24318 27357 :=
  horiz r011_272 r011_273

theorem j011_300 : Rect 3 34 17 18 27357 30397 :=
  horiz r011_274 r011_275

theorem j011_301 : Rect 3 34 17 18 24318 30397 :=
  horiz j011_299 j011_300

theorem j011_302 : Rect 3 34 17 18 30397 33436 :=
  horiz r011_276 r011_277

theorem j011_303 : Rect 3 34 17 18 33436 36476 :=
  horiz r011_278 r011_279

theorem j011_304 : Rect 3 34 17 18 30397 36476 :=
  horiz j011_302 j011_303

theorem j011_305 : Rect 3 34 17 18 24318 36476 :=
  horiz j011_301 j011_304

theorem j011_306 : Rect 3 34 17 18 36476 39515 :=
  horiz r011_280 r011_281

theorem j011_307 : Rect 3 34 17 18 39515 42555 :=
  horiz r011_282 r011_283

theorem j011_308 : Rect 3 34 17 18 36476 42555 :=
  horiz j011_306 j011_307

theorem j011_309 : Rect 3 34 17 18 42555 45595 :=
  horiz r011_284 r011_285

theorem j011_310 : Rect 3 34 17 18 45595 48635 :=
  horiz r011_286 r011_287

theorem j011_311 : Rect 3 34 17 18 42555 48635 :=
  horiz j011_309 j011_310

theorem j011_312 : Rect 3 34 17 18 36476 48635 :=
  horiz j011_308 j011_311

theorem j011_313 : Rect 3 34 17 18 24318 48635 :=
  horiz j011_305 j011_312

theorem j011_314 : Rect 3 34 17 18 1 48635 :=
  horiz j011_298 j011_313

theorem b011_17_18 : Done 3 34 [⟨17,18,48634,0⟩] :=
  one (R := 48634) j011_314

theorem j011_316 : Rect 3 34 18 19 1 2797 :=
  horiz r011_288 r011_289

theorem j011_317 : Rect 3 34 18 19 2797 5594 :=
  horiz r011_290 r011_291

theorem j011_318 : Rect 3 34 18 19 1 5594 :=
  horiz j011_316 j011_317

theorem j011_319 : Rect 3 34 18 19 5594 8390 :=
  horiz r011_292 r011_293

theorem j011_320 : Rect 3 34 18 19 8390 11187 :=
  horiz r011_294 r011_295

theorem j011_321 : Rect 3 34 18 19 5594 11187 :=
  horiz j011_319 j011_320

theorem j011_322 : Rect 3 34 18 19 1 11187 :=
  horiz j011_318 j011_321

theorem j011_323 : Rect 3 34 18 19 11187 13983 :=
  horiz r011_296 r011_297

theorem j011_324 : Rect 3 34 18 19 13983 16780 :=
  horiz r011_298 r011_299

theorem j011_325 : Rect 3 34 18 19 11187 16780 :=
  horiz j011_323 j011_324

theorem j011_326 : Rect 3 34 18 19 16780 19576 :=
  horiz r011_300 r011_301

theorem j011_327 : Rect 3 34 18 19 19576 22373 :=
  horiz r011_302 r011_303

theorem j011_328 : Rect 3 34 18 19 16780 22373 :=
  horiz j011_326 j011_327

theorem j011_329 : Rect 3 34 18 19 11187 22373 :=
  horiz j011_325 j011_328

theorem j011_330 : Rect 3 34 18 19 1 22373 :=
  horiz j011_322 j011_329

theorem j011_331 : Rect 3 34 18 19 22373 25169 :=
  horiz r011_304 r011_305

theorem j011_332 : Rect 3 34 18 19 25169 27966 :=
  horiz r011_306 r011_307

theorem j011_333 : Rect 3 34 18 19 22373 27966 :=
  horiz j011_331 j011_332

theorem j011_334 : Rect 3 34 18 19 27966 30762 :=
  horiz r011_308 r011_309

theorem j011_335 : Rect 3 34 18 19 30762 33559 :=
  horiz r011_310 r011_311

theorem j011_336 : Rect 3 34 18 19 27966 33559 :=
  horiz j011_334 j011_335

theorem j011_337 : Rect 3 34 18 19 22373 33559 :=
  horiz j011_333 j011_336

theorem j011_338 : Rect 3 34 18 19 33559 36355 :=
  horiz r011_312 r011_313

theorem j011_339 : Rect 3 34 18 19 36355 39152 :=
  horiz r011_314 r011_315

theorem j011_340 : Rect 3 34 18 19 33559 39152 :=
  horiz j011_338 j011_339

theorem j011_341 : Rect 3 34 18 19 39152 41949 :=
  horiz r011_316 r011_317

theorem j011_342 : Rect 3 34 18 19 41949 44746 :=
  horiz r011_318 r011_319

theorem j011_343 : Rect 3 34 18 19 39152 44746 :=
  horiz j011_341 j011_342

theorem j011_344 : Rect 3 34 18 19 33559 44746 :=
  horiz j011_340 j011_343

theorem j011_345 : Rect 3 34 18 19 22373 44746 :=
  horiz j011_337 j011_344

theorem j011_346 : Rect 3 34 18 19 1 44746 :=
  horiz j011_330 j011_345

theorem b011_18_19 : Done 3 34 [⟨18,19,44745,0⟩] :=
  one (R := 44745) j011_346

theorem j011_348 : Rect 3 34 19 20 1 2388 :=
  horiz r011_320 r011_321

theorem j011_349 : Rect 3 34 19 20 2388 4776 :=
  horiz r011_322 r011_323

theorem j011_350 : Rect 3 34 19 20 1 4776 :=
  horiz j011_348 j011_349

theorem j011_351 : Rect 3 34 19 20 4776 7164 :=
  horiz r011_324 r011_325

theorem j011_352 : Rect 3 34 19 20 7164 9552 :=
  horiz r011_326 r011_327

theorem j011_353 : Rect 3 34 19 20 4776 9552 :=
  horiz j011_351 j011_352

theorem j011_354 : Rect 3 34 19 20 1 9552 :=
  horiz j011_350 j011_353

theorem j011_355 : Rect 3 34 19 20 9552 11940 :=
  horiz r011_328 r011_329

theorem j011_356 : Rect 3 34 19 20 11940 14328 :=
  horiz r011_330 r011_331

theorem j011_357 : Rect 3 34 19 20 9552 14328 :=
  horiz j011_355 j011_356

theorem j011_358 : Rect 3 34 19 20 14328 16716 :=
  horiz r011_332 r011_333

theorem j011_359 : Rect 3 34 19 20 16716 19104 :=
  horiz r011_334 r011_335

theorem j011_360 : Rect 3 34 19 20 14328 19104 :=
  horiz j011_358 j011_359

theorem j011_361 : Rect 3 34 19 20 9552 19104 :=
  horiz j011_357 j011_360

theorem j011_362 : Rect 3 34 19 20 1 19104 :=
  horiz j011_354 j011_361

theorem j011_363 : Rect 3 34 19 20 19104 21492 :=
  horiz r011_336 r011_337

theorem j011_364 : Rect 3 34 19 20 21492 23880 :=
  horiz r011_338 r011_339

theorem j011_365 : Rect 3 34 19 20 19104 23880 :=
  horiz j011_363 j011_364

theorem j011_366 : Rect 3 34 19 20 23880 26268 :=
  horiz r011_340 r011_341

theorem j011_367 : Rect 3 34 19 20 26268 28656 :=
  horiz r011_342 r011_343

theorem j011_368 : Rect 3 34 19 20 23880 28656 :=
  horiz j011_366 j011_367

theorem j011_369 : Rect 3 34 19 20 19104 28656 :=
  horiz j011_365 j011_368

theorem j011_370 : Rect 3 34 19 20 28656 31044 :=
  horiz r011_344 r011_345

theorem j011_371 : Rect 3 34 19 20 31044 33432 :=
  horiz r011_346 r011_347

theorem j011_372 : Rect 3 34 19 20 28656 33432 :=
  horiz j011_370 j011_371

theorem j011_373 : Rect 3 34 19 20 33432 35820 :=
  horiz r011_348 r011_349

theorem j011_374 : Rect 3 34 19 20 35820 38208 :=
  horiz r011_350 r011_351

theorem j011_375 : Rect 3 34 19 20 33432 38208 :=
  horiz j011_373 j011_374

theorem j011_376 : Rect 3 34 19 20 28656 38208 :=
  horiz j011_372 j011_375

theorem j011_377 : Rect 3 34 19 20 19104 38208 :=
  horiz j011_369 j011_376

theorem j011_378 : Rect 3 34 19 20 1 38208 :=
  horiz j011_362 j011_377

theorem b011_19_20 : Done 3 34 [⟨19,20,38207,0⟩] :=
  one (R := 38207) j011_378

theorem b011_18_20 : Done 3 34 [⟨18,19,44745,0⟩,⟨19,20,38207,0⟩] :=
  join b011_18_19 b011_19_20

theorem b011_17_20 : Done 3 34 [⟨17,18,48634,0⟩,⟨18,19,44745,0⟩,⟨19,20,38207,0⟩] :=
  join b011_17_18 b011_18_20

theorem j011_382 : Rect 3 34 20 21 1 2216 :=
  horiz r011_352 r011_353

theorem j011_383 : Rect 3 34 20 21 2216 4431 :=
  horiz r011_354 r011_355

theorem j011_384 : Rect 3 34 20 21 1 4431 :=
  horiz j011_382 j011_383

theorem j011_385 : Rect 3 34 20 21 4431 6646 :=
  horiz r011_356 r011_357

theorem j011_386 : Rect 3 34 20 21 6646 8862 :=
  horiz r011_358 r011_359

theorem j011_387 : Rect 3 34 20 21 4431 8862 :=
  horiz j011_385 j011_386

theorem j011_388 : Rect 3 34 20 21 1 8862 :=
  horiz j011_384 j011_387

theorem j011_389 : Rect 3 34 20 21 8862 11077 :=
  horiz r011_360 r011_361

theorem j011_390 : Rect 3 34 20 21 11077 13293 :=
  horiz r011_362 r011_363

theorem j011_391 : Rect 3 34 20 21 8862 13293 :=
  horiz j011_389 j011_390

theorem j011_392 : Rect 3 34 20 21 13293 15508 :=
  horiz r011_364 r011_365

theorem j011_393 : Rect 3 34 20 21 15508 17724 :=
  horiz r011_366 r011_367

theorem j011_394 : Rect 3 34 20 21 13293 17724 :=
  horiz j011_392 j011_393

theorem j011_395 : Rect 3 34 20 21 8862 17724 :=
  horiz j011_391 j011_394

theorem j011_396 : Rect 3 34 20 21 1 17724 :=
  horiz j011_388 j011_395

theorem j011_397 : Rect 3 34 20 21 17724 19939 :=
  horiz r011_368 r011_369

theorem j011_398 : Rect 3 34 20 21 19939 22154 :=
  horiz r011_370 r011_371

theorem j011_399 : Rect 3 34 20 21 17724 22154 :=
  horiz j011_397 j011_398

theorem j011_400 : Rect 3 34 20 21 22154 24369 :=
  horiz r011_372 r011_373

theorem j011_401 : Rect 3 34 20 21 24369 26585 :=
  horiz r011_374 r011_375

theorem j011_402 : Rect 3 34 20 21 22154 26585 :=
  horiz j011_400 j011_401

theorem j011_403 : Rect 3 34 20 21 17724 26585 :=
  horiz j011_399 j011_402

theorem j011_404 : Rect 3 34 20 21 26585 28800 :=
  horiz r011_376 r011_377

theorem j011_405 : Rect 3 34 20 21 28800 31016 :=
  horiz r011_378 r011_379

theorem j011_406 : Rect 3 34 20 21 26585 31016 :=
  horiz j011_404 j011_405

theorem j011_407 : Rect 3 34 20 21 31016 33231 :=
  horiz r011_380 r011_381

theorem j011_408 : Rect 3 34 20 21 33231 35447 :=
  horiz r011_382 r011_383

theorem j011_409 : Rect 3 34 20 21 31016 35447 :=
  horiz j011_407 j011_408

theorem j011_410 : Rect 3 34 20 21 26585 35447 :=
  horiz j011_406 j011_409

theorem j011_411 : Rect 3 34 20 21 17724 35447 :=
  horiz j011_403 j011_410

theorem j011_412 : Rect 3 34 20 21 1 35447 :=
  horiz j011_396 j011_411

theorem b011_20_21 : Done 3 34 [⟨20,21,35446,0⟩] :=
  one (R := 35446) j011_412

theorem j011_414 : Rect 3 34 21 22 1 1921 :=
  horiz r011_384 r011_385

theorem j011_415 : Rect 3 34 21 22 1921 3841 :=
  horiz r011_386 r011_387

theorem j011_416 : Rect 3 34 21 22 1 3841 :=
  horiz j011_414 j011_415

theorem j011_417 : Rect 3 34 21 22 3841 5761 :=
  horiz r011_388 r011_389

theorem j011_418 : Rect 3 34 21 22 5761 7682 :=
  horiz r011_390 r011_391

theorem j011_419 : Rect 3 34 21 22 3841 7682 :=
  horiz j011_417 j011_418

theorem j011_420 : Rect 3 34 21 22 1 7682 :=
  horiz j011_416 j011_419

theorem j011_421 : Rect 3 34 21 22 7682 9602 :=
  horiz r011_392 r011_393

theorem j011_422 : Rect 3 34 21 22 9602 11523 :=
  horiz r011_394 r011_395

theorem j011_423 : Rect 3 34 21 22 7682 11523 :=
  horiz j011_421 j011_422

theorem j011_424 : Rect 3 34 21 22 11523 13443 :=
  horiz r011_396 r011_397

theorem j011_425 : Rect 3 34 21 22 13443 15364 :=
  horiz r011_398 r011_399

theorem j011_426 : Rect 3 34 21 22 11523 15364 :=
  horiz j011_424 j011_425

theorem j011_427 : Rect 3 34 21 22 7682 15364 :=
  horiz j011_423 j011_426

theorem j011_428 : Rect 3 34 21 22 1 15364 :=
  horiz j011_420 j011_427

theorem j011_429 : Rect 3 34 21 22 15364 17284 :=
  horiz r011_400 r011_401

theorem j011_430 : Rect 3 34 21 22 17284 19204 :=
  horiz r011_402 r011_403

theorem j011_431 : Rect 3 34 21 22 15364 19204 :=
  horiz j011_429 j011_430

theorem j011_432 : Rect 3 34 21 22 19204 21124 :=
  horiz r011_404 r011_405

theorem j011_433 : Rect 3 34 21 22 21124 23045 :=
  horiz r011_406 r011_407

theorem j011_434 : Rect 3 34 21 22 19204 23045 :=
  horiz j011_432 j011_433

theorem j011_435 : Rect 3 34 21 22 15364 23045 :=
  horiz j011_431 j011_434

theorem j011_436 : Rect 3 34 21 22 23045 24965 :=
  horiz r011_408 r011_409

theorem j011_437 : Rect 3 34 21 22 24965 26886 :=
  horiz r011_410 r011_411

theorem j011_438 : Rect 3 34 21 22 23045 26886 :=
  horiz j011_436 j011_437

theorem j011_439 : Rect 3 34 21 22 26886 28806 :=
  horiz r011_412 r011_413

theorem j011_440 : Rect 3 34 21 22 28806 30727 :=
  horiz r011_414 r011_415

theorem j011_441 : Rect 3 34 21 22 26886 30727 :=
  horiz j011_439 j011_440

theorem j011_442 : Rect 3 34 21 22 23045 30727 :=
  horiz j011_438 j011_441

theorem j011_443 : Rect 3 34 21 22 15364 30727 :=
  horiz j011_435 j011_442

theorem j011_444 : Rect 3 34 21 22 1 30727 :=
  horiz j011_428 j011_443

theorem b011_21_22 : Done 3 34 [⟨21,22,30726,0⟩] :=
  one (R := 30726) j011_444

theorem j011_446 : Rect 3 34 22 23 1 1794 :=
  horiz r011_416 r011_417

theorem j011_447 : Rect 3 34 22 23 1794 3588 :=
  horiz r011_418 r011_419

theorem j011_448 : Rect 3 34 22 23 1 3588 :=
  horiz j011_446 j011_447

theorem j011_449 : Rect 3 34 22 23 3588 5382 :=
  horiz r011_420 r011_421

theorem j011_450 : Rect 3 34 22 23 5382 7176 :=
  horiz r011_422 r011_423

theorem j011_451 : Rect 3 34 22 23 3588 7176 :=
  horiz j011_449 j011_450

theorem j011_452 : Rect 3 34 22 23 1 7176 :=
  horiz j011_448 j011_451

theorem j011_453 : Rect 3 34 22 23 7176 8969 :=
  horiz r011_424 r011_425

theorem j011_454 : Rect 3 34 22 23 8969 10763 :=
  horiz r011_426 r011_427

theorem j011_455 : Rect 3 34 22 23 7176 10763 :=
  horiz j011_453 j011_454

theorem j011_456 : Rect 3 34 22 23 10763 12557 :=
  horiz r011_428 r011_429

theorem j011_457 : Rect 3 34 22 23 12557 14351 :=
  horiz r011_430 r011_431

theorem j011_458 : Rect 3 34 22 23 10763 14351 :=
  horiz j011_456 j011_457

theorem j011_459 : Rect 3 34 22 23 7176 14351 :=
  horiz j011_455 j011_458

theorem j011_460 : Rect 3 34 22 23 1 14351 :=
  horiz j011_452 j011_459

theorem j011_461 : Rect 3 34 22 23 14351 16144 :=
  horiz r011_432 r011_433

theorem j011_462 : Rect 3 34 22 23 16144 17938 :=
  horiz r011_434 r011_435

theorem j011_463 : Rect 3 34 22 23 14351 17938 :=
  horiz j011_461 j011_462

theorem j011_464 : Rect 3 34 22 23 17938 19732 :=
  horiz r011_436 r011_437

theorem j011_465 : Rect 3 34 22 23 19732 21526 :=
  horiz r011_438 r011_439

theorem j011_466 : Rect 3 34 22 23 17938 21526 :=
  horiz j011_464 j011_465

theorem j011_467 : Rect 3 34 22 23 14351 21526 :=
  horiz j011_463 j011_466

theorem j011_468 : Rect 3 34 22 23 21526 23320 :=
  horiz r011_440 r011_441

theorem j011_469 : Rect 3 34 22 23 23320 25114 :=
  horiz r011_442 r011_443

theorem j011_470 : Rect 3 34 22 23 21526 25114 :=
  horiz j011_468 j011_469

theorem j011_471 : Rect 3 34 22 23 25114 26908 :=
  horiz r011_444 r011_445

theorem j011_472 : Rect 3 34 22 23 26908 28702 :=
  horiz r011_446 r011_447

theorem j011_473 : Rect 3 34 22 23 25114 28702 :=
  horiz j011_471 j011_472

theorem j011_474 : Rect 3 34 22 23 21526 28702 :=
  horiz j011_470 j011_473

theorem j011_475 : Rect 3 34 22 23 14351 28702 :=
  horiz j011_467 j011_474

theorem j011_476 : Rect 3 34 22 23 1 28702 :=
  horiz j011_460 j011_475

theorem b011_22_23 : Done 3 34 [⟨22,23,28701,0⟩] :=
  one (R := 28701) j011_476

theorem b011_21_23 : Done 3 34 [⟨21,22,30726,0⟩,⟨22,23,28701,0⟩] :=
  join b011_21_22 b011_22_23

theorem b011_20_23 : Done 3 34 [⟨20,21,35446,0⟩,⟨21,22,30726,0⟩,⟨22,23,28701,0⟩] :=
  join b011_20_21 b011_21_23

theorem b011_17_23 : Done 3 34 [⟨17,18,48634,0⟩,⟨18,19,44745,0⟩,⟨19,20,38207,0⟩,⟨20,21,35446,0⟩,⟨21,22,30726,0⟩,⟨22,23,28701,0⟩] :=
  join b011_17_20 b011_20_23

theorem b011_11_23 : Done 3 34 [⟨11,12,123712,125328⟩,⟨12,13,109172,121894⟩,⟨13,14,86656,0⟩,⟨14,15,77850,0⟩,⟨15,16,63730,0⟩,⟨16,17,58026,0⟩,⟨17,18,48634,0⟩,⟨18,19,44745,0⟩,⟨19,20,38207,0⟩,⟨20,21,35446,0⟩,⟨21,22,30726,0⟩,⟨22,23,28701,0⟩] :=
  join b011_11_17 b011_17_23

theorem b011_0_23 : Done 3 34 [⟨0,1,368609688,741455⟩,⟨1,2,9860166,331588⟩,⟨2,3,4624834,280243⟩,⟨3,4,1672758,223557⟩,⟨4,5,1148667,205642⟩,⟨5,6,628140,179829⟩,⟨6,7,489070,170101⟩,⟨7,8,318184,154603⟩,⟨8,9,263755,148290⟩,⟨9,10,188873,137684⟩,⟨10,11,162555,133168⟩,⟨11,12,123712,125328⟩,⟨12,13,109172,121894⟩,⟨13,14,86656,0⟩,⟨14,15,77850,0⟩,⟨15,16,63730,0⟩,⟨16,17,58026,0⟩,⟨17,18,48634,0⟩,⟨18,19,44745,0⟩,⟨19,20,38207,0⟩,⟨20,21,35446,0⟩,⟨21,22,30726,0⟩,⟨22,23,28701,0⟩] :=
  join b011_0_11 b011_11_23

theorem j011_483 : Rect 3 34 23 24 1 1575 :=
  horiz r011_448 r011_449

theorem j011_484 : Rect 3 34 23 24 1575 3149 :=
  horiz r011_450 r011_451

theorem j011_485 : Rect 3 34 23 24 1 3149 :=
  horiz j011_483 j011_484

theorem j011_486 : Rect 3 34 23 24 3149 4723 :=
  horiz r011_452 r011_453

theorem j011_487 : Rect 3 34 23 24 4723 6298 :=
  horiz r011_454 r011_455

theorem j011_488 : Rect 3 34 23 24 3149 6298 :=
  horiz j011_486 j011_487

theorem j011_489 : Rect 3 34 23 24 1 6298 :=
  horiz j011_485 j011_488

theorem j011_490 : Rect 3 34 23 24 6298 7872 :=
  horiz r011_456 r011_457

theorem j011_491 : Rect 3 34 23 24 7872 9447 :=
  horiz r011_458 r011_459

theorem j011_492 : Rect 3 34 23 24 6298 9447 :=
  horiz j011_490 j011_491

theorem j011_493 : Rect 3 34 23 24 9447 11021 :=
  horiz r011_460 r011_461

theorem j011_494 : Rect 3 34 23 24 11021 12596 :=
  horiz r011_462 r011_463

theorem j011_495 : Rect 3 34 23 24 9447 12596 :=
  horiz j011_493 j011_494

theorem j011_496 : Rect 3 34 23 24 6298 12596 :=
  horiz j011_492 j011_495

theorem j011_497 : Rect 3 34 23 24 1 12596 :=
  horiz j011_489 j011_496

theorem j011_498 : Rect 3 34 23 24 12596 14170 :=
  horiz r011_464 r011_465

theorem j011_499 : Rect 3 34 23 24 14170 15744 :=
  horiz r011_466 r011_467

theorem j011_500 : Rect 3 34 23 24 12596 15744 :=
  horiz j011_498 j011_499

theorem j011_501 : Rect 3 34 23 24 15744 17318 :=
  horiz r011_468 r011_469

theorem j011_502 : Rect 3 34 23 24 17318 18893 :=
  horiz r011_470 r011_471

theorem j011_503 : Rect 3 34 23 24 15744 18893 :=
  horiz j011_501 j011_502

theorem j011_504 : Rect 3 34 23 24 12596 18893 :=
  horiz j011_500 j011_503

theorem j011_505 : Rect 3 34 23 24 18893 20467 :=
  horiz r011_472 r011_473

theorem j011_506 : Rect 3 34 23 24 20467 22042 :=
  horiz r011_474 r011_475

theorem j011_507 : Rect 3 34 23 24 18893 22042 :=
  horiz j011_505 j011_506

theorem j011_508 : Rect 3 34 23 24 22042 23616 :=
  horiz r011_476 r011_477

theorem j011_509 : Rect 3 34 23 24 23616 25191 :=
  horiz r011_478 r011_479

theorem j011_510 : Rect 3 34 23 24 22042 25191 :=
  horiz j011_508 j011_509

theorem j011_511 : Rect 3 34 23 24 18893 25191 :=
  horiz j011_507 j011_510

theorem j011_512 : Rect 3 34 23 24 12596 25191 :=
  horiz j011_504 j011_511

theorem j011_513 : Rect 3 34 23 24 1 25191 :=
  horiz j011_497 j011_512

theorem b011_23_24 : Done 3 34 [⟨23,24,25190,0⟩] :=
  one (R := 25190) j011_513

theorem j011_515 : Rect 3 34 24 25 1 2959 :=
  horiz r011_480 r011_481

theorem j011_516 : Rect 3 34 24 25 2959 5917 :=
  horiz r011_482 r011_483

theorem j011_517 : Rect 3 34 24 25 1 5917 :=
  horiz j011_515 j011_516

theorem j011_518 : Rect 3 34 24 25 5917 8875 :=
  horiz r011_484 r011_485

theorem j011_519 : Rect 3 34 24 25 8875 11833 :=
  horiz r011_486 r011_487

theorem j011_520 : Rect 3 34 24 25 5917 11833 :=
  horiz j011_518 j011_519

theorem j011_521 : Rect 3 34 24 25 1 11833 :=
  horiz j011_517 j011_520

theorem j011_522 : Rect 3 34 24 25 11833 14791 :=
  horiz r011_488 r011_489

theorem j011_523 : Rect 3 34 24 25 14791 17749 :=
  horiz r011_490 r011_491

theorem j011_524 : Rect 3 34 24 25 11833 17749 :=
  horiz j011_522 j011_523

theorem j011_525 : Rect 3 34 24 25 17749 20707 :=
  horiz r011_492 r011_493

theorem j011_526 : Rect 3 34 24 25 20707 23665 :=
  horiz r011_494 r011_495

theorem j011_527 : Rect 3 34 24 25 17749 23665 :=
  horiz j011_525 j011_526

theorem j011_528 : Rect 3 34 24 25 11833 23665 :=
  horiz j011_524 j011_527

theorem j011_529 : Rect 3 34 24 25 1 23665 :=
  horiz j011_521 j011_528

theorem b011_24_25 : Done 3 34 [⟨24,25,23664,0⟩] :=
  one (R := 23664) j011_529

theorem b011_23_25 : Done 3 34 [⟨23,24,25190,0⟩,⟨24,25,23664,0⟩] :=
  join b011_23_24 b011_24_25

theorem j011_532 : Rect 3 34 25 26 1 2624 :=
  horiz r011_496 r011_497

theorem j011_533 : Rect 3 34 25 26 2624 5247 :=
  horiz r011_498 r011_499

theorem j011_534 : Rect 3 34 25 26 1 5247 :=
  horiz j011_532 j011_533

theorem j011_535 : Rect 3 34 25 26 5247 7870 :=
  horiz r011_500 r011_501

theorem j011_536 : Rect 3 34 25 26 7870 10494 :=
  horiz r011_502 r011_503

theorem j011_537 : Rect 3 34 25 26 5247 10494 :=
  horiz j011_535 j011_536

theorem j011_538 : Rect 3 34 25 26 1 10494 :=
  horiz j011_534 j011_537

theorem j011_539 : Rect 3 34 25 26 10494 13117 :=
  horiz r011_504 r011_505

theorem j011_540 : Rect 3 34 25 26 13117 15741 :=
  horiz r011_506 r011_507

theorem j011_541 : Rect 3 34 25 26 10494 15741 :=
  horiz j011_539 j011_540

theorem j011_542 : Rect 3 34 25 26 15741 18364 :=
  horiz r011_508 r011_509

theorem j011_543 : Rect 3 34 25 26 18364 20988 :=
  horiz r011_510 r011_511

theorem j011_544 : Rect 3 34 25 26 15741 20988 :=
  horiz j011_542 j011_543

theorem j011_545 : Rect 3 34 25 26 10494 20988 :=
  horiz j011_541 j011_544

theorem j011_546 : Rect 3 34 25 26 1 20988 :=
  horiz j011_538 j011_545

theorem b011_25_26 : Done 3 34 [⟨25,26,20987,0⟩] :=
  one (R := 20987) j011_546

theorem j011_548 : Rect 3 34 26 27 1 2477 :=
  horiz r011_512 r011_513

theorem j011_549 : Rect 3 34 26 27 2477 4953 :=
  horiz r011_514 r011_515

theorem j011_550 : Rect 3 34 26 27 1 4953 :=
  horiz j011_548 j011_549

theorem j011_551 : Rect 3 34 26 27 4953 7429 :=
  horiz r011_516 r011_517

theorem j011_552 : Rect 3 34 26 27 7429 9906 :=
  horiz r011_518 r011_519

theorem j011_553 : Rect 3 34 26 27 4953 9906 :=
  horiz j011_551 j011_552

theorem j011_554 : Rect 3 34 26 27 1 9906 :=
  horiz j011_550 j011_553

theorem j011_555 : Rect 3 34 26 27 9906 12382 :=
  horiz r011_520 r011_521

theorem j011_556 : Rect 3 34 26 27 12382 14858 :=
  horiz r011_522 r011_523

theorem j011_557 : Rect 3 34 26 27 9906 14858 :=
  horiz j011_555 j011_556

theorem j011_558 : Rect 3 34 26 27 14858 17334 :=
  horiz r011_524 r011_525

theorem j011_559 : Rect 3 34 26 27 17334 19811 :=
  horiz r011_526 r011_527

theorem j011_560 : Rect 3 34 26 27 14858 19811 :=
  horiz j011_558 j011_559

theorem j011_561 : Rect 3 34 26 27 9906 19811 :=
  horiz j011_557 j011_560

theorem j011_562 : Rect 3 34 26 27 1 19811 :=
  horiz j011_554 j011_561

theorem b011_26_27 : Done 3 34 [⟨26,27,19810,0⟩] :=
  one (R := 19810) j011_562

theorem j011_564 : Rect 3 34 27 28 1 2216 :=
  horiz r011_528 r011_529

theorem j011_565 : Rect 3 34 27 28 2216 4432 :=
  horiz r011_530 r011_531

theorem j011_566 : Rect 3 34 27 28 1 4432 :=
  horiz j011_564 j011_565

theorem j011_567 : Rect 3 34 27 28 4432 6648 :=
  horiz r011_532 r011_533

theorem j011_568 : Rect 3 34 27 28 6648 8864 :=
  horiz r011_534 r011_535

theorem j011_569 : Rect 3 34 27 28 4432 8864 :=
  horiz j011_567 j011_568

theorem j011_570 : Rect 3 34 27 28 1 8864 :=
  horiz j011_566 j011_569

theorem j011_571 : Rect 3 34 27 28 8864 11080 :=
  horiz r011_536 r011_537

theorem j011_572 : Rect 3 34 27 28 11080 13296 :=
  horiz r011_538 r011_539

theorem j011_573 : Rect 3 34 27 28 8864 13296 :=
  horiz j011_571 j011_572

theorem j011_574 : Rect 3 34 27 28 13296 15512 :=
  horiz r011_540 r011_541

theorem j011_575 : Rect 3 34 27 28 15512 17728 :=
  horiz r011_542 r011_543

theorem j011_576 : Rect 3 34 27 28 13296 17728 :=
  horiz j011_574 j011_575

theorem j011_577 : Rect 3 34 27 28 8864 17728 :=
  horiz j011_573 j011_576

theorem j011_578 : Rect 3 34 27 28 1 17728 :=
  horiz j011_570 j011_577

theorem b011_27_28 : Done 3 34 [⟨27,28,17727,0⟩] :=
  one (R := 17727) j011_578

theorem b011_26_28 : Done 3 34 [⟨26,27,19810,0⟩,⟨27,28,17727,0⟩] :=
  join b011_26_27 b011_27_28

theorem b011_25_28 : Done 3 34 [⟨25,26,20987,0⟩,⟨26,27,19810,0⟩,⟨27,28,17727,0⟩] :=
  join b011_25_26 b011_26_28

theorem b011_23_28 : Done 3 34 [⟨23,24,25190,0⟩,⟨24,25,23664,0⟩,⟨25,26,20987,0⟩,⟨26,27,19810,0⟩,⟨27,28,17727,0⟩] :=
  join b011_23_25 b011_25_28

theorem j011_583 : Rect 3 34 28 29 1 2101 :=
  horiz r011_544 r011_545

theorem j011_584 : Rect 3 34 28 29 2101 4201 :=
  horiz r011_546 r011_547

theorem j011_585 : Rect 3 34 28 29 1 4201 :=
  horiz j011_583 j011_584

theorem j011_586 : Rect 3 34 28 29 4201 6301 :=
  horiz r011_548 r011_549

theorem j011_587 : Rect 3 34 28 29 6301 8402 :=
  horiz r011_550 r011_551

theorem j011_588 : Rect 3 34 28 29 4201 8402 :=
  horiz j011_586 j011_587

theorem j011_589 : Rect 3 34 28 29 1 8402 :=
  horiz j011_585 j011_588

theorem j011_590 : Rect 3 34 28 29 8402 10502 :=
  horiz r011_552 r011_553

theorem j011_591 : Rect 3 34 28 29 10502 12602 :=
  horiz r011_554 r011_555

theorem j011_592 : Rect 3 34 28 29 8402 12602 :=
  horiz j011_590 j011_591

theorem j011_593 : Rect 3 34 28 29 12602 14702 :=
  horiz r011_556 r011_557

theorem j011_594 : Rect 3 34 28 29 14702 16803 :=
  horiz r011_558 r011_559

theorem j011_595 : Rect 3 34 28 29 12602 16803 :=
  horiz j011_593 j011_594

theorem j011_596 : Rect 3 34 28 29 8402 16803 :=
  horiz j011_592 j011_595

theorem j011_597 : Rect 3 34 28 29 1 16803 :=
  horiz j011_589 j011_596

theorem b011_28_29 : Done 3 34 [⟨28,29,16802,0⟩] :=
  one (R := 16802) j011_597

theorem j011_599 : Rect 3 34 29 30 1 1894 :=
  horiz r011_560 r011_561

theorem j011_600 : Rect 3 34 29 30 1894 3788 :=
  horiz r011_562 r011_563

theorem j011_601 : Rect 3 34 29 30 1 3788 :=
  horiz j011_599 j011_600

theorem j011_602 : Rect 3 34 29 30 3788 5682 :=
  horiz r011_564 r011_565

theorem j011_603 : Rect 3 34 29 30 5682 7576 :=
  horiz r011_566 r011_567

theorem j011_604 : Rect 3 34 29 30 3788 7576 :=
  horiz j011_602 j011_603

theorem j011_605 : Rect 3 34 29 30 1 7576 :=
  horiz j011_601 j011_604

theorem j011_606 : Rect 3 34 29 30 7576 9469 :=
  horiz r011_568 r011_569

theorem j011_607 : Rect 3 34 29 30 9469 11363 :=
  horiz r011_570 r011_571

theorem j011_608 : Rect 3 34 29 30 7576 11363 :=
  horiz j011_606 j011_607

theorem j011_609 : Rect 3 34 29 30 11363 13257 :=
  horiz r011_572 r011_573

theorem j011_610 : Rect 3 34 29 30 13257 15151 :=
  horiz r011_574 r011_575

theorem j011_611 : Rect 3 34 29 30 11363 15151 :=
  horiz j011_609 j011_610

theorem j011_612 : Rect 3 34 29 30 7576 15151 :=
  horiz j011_608 j011_611

theorem j011_613 : Rect 3 34 29 30 1 15151 :=
  horiz j011_605 j011_612

theorem b011_29_30 : Done 3 34 [⟨29,30,15150,0⟩] :=
  one (R := 15150) j011_613

theorem j011_615 : Rect 3 34 30 31 1 1802 :=
  horiz r011_576 r011_577

theorem j011_616 : Rect 3 34 30 31 1802 3603 :=
  horiz r011_578 r011_579

theorem j011_617 : Rect 3 34 30 31 1 3603 :=
  horiz j011_615 j011_616

theorem j011_618 : Rect 3 34 30 31 3603 5404 :=
  horiz r011_580 r011_581

theorem j011_619 : Rect 3 34 30 31 5404 7206 :=
  horiz r011_582 r011_583

theorem j011_620 : Rect 3 34 30 31 3603 7206 :=
  horiz j011_618 j011_619

theorem j011_621 : Rect 3 34 30 31 1 7206 :=
  horiz j011_617 j011_620

theorem j011_622 : Rect 3 34 30 31 7206 9007 :=
  horiz r011_584 r011_585

theorem j011_623 : Rect 3 34 30 31 9007 10809 :=
  horiz r011_586 r011_587

theorem j011_624 : Rect 3 34 30 31 7206 10809 :=
  horiz j011_622 j011_623

theorem j011_625 : Rect 3 34 30 31 10809 12610 :=
  horiz r011_588 r011_589

theorem j011_626 : Rect 3 34 30 31 12610 14412 :=
  horiz r011_590 r011_591

theorem j011_627 : Rect 3 34 30 31 10809 14412 :=
  horiz j011_625 j011_626

theorem j011_628 : Rect 3 34 30 31 7206 14412 :=
  horiz j011_624 j011_627

theorem j011_629 : Rect 3 34 30 31 1 14412 :=
  horiz j011_621 j011_628

theorem b011_30_31 : Done 3 34 [⟨30,31,14411,0⟩] :=
  one (R := 14411) j011_629

theorem b011_29_31 : Done 3 34 [⟨29,30,15150,0⟩,⟨30,31,14411,0⟩] :=
  join b011_29_30 b011_30_31

theorem b011_28_31 : Done 3 34 [⟨28,29,16802,0⟩,⟨29,30,15150,0⟩,⟨30,31,14411,0⟩] :=
  join b011_28_29 b011_29_31

theorem j011_633 : Rect 3 34 31 32 1 1636 :=
  horiz r011_592 r011_593

theorem j011_634 : Rect 3 34 31 32 1636 3271 :=
  horiz r011_594 r011_595

theorem j011_635 : Rect 3 34 31 32 1 3271 :=
  horiz j011_633 j011_634

theorem j011_636 : Rect 3 34 31 32 3271 4906 :=
  horiz r011_596 r011_597

theorem j011_637 : Rect 3 34 31 32 4906 6542 :=
  horiz r011_598 r011_599

theorem j011_638 : Rect 3 34 31 32 3271 6542 :=
  horiz j011_636 j011_637

theorem j011_639 : Rect 3 34 31 32 1 6542 :=
  horiz j011_635 j011_638

theorem j011_640 : Rect 3 34 31 32 6542 8177 :=
  horiz r011_600 r011_601

theorem j011_641 : Rect 3 34 31 32 8177 9812 :=
  horiz r011_602 r011_603

theorem j011_642 : Rect 3 34 31 32 6542 9812 :=
  horiz j011_640 j011_641

theorem j011_643 : Rect 3 34 31 32 9812 11447 :=
  horiz r011_604 r011_605

theorem j011_644 : Rect 3 34 31 32 11447 13083 :=
  horiz r011_606 r011_607

theorem j011_645 : Rect 3 34 31 32 9812 13083 :=
  horiz j011_643 j011_644

theorem j011_646 : Rect 3 34 31 32 6542 13083 :=
  horiz j011_642 j011_645

theorem j011_647 : Rect 3 34 31 32 1 13083 :=
  horiz j011_639 j011_646

theorem b011_31_32 : Done 3 34 [⟨31,32,13082,0⟩] :=
  one (R := 13082) j011_647

theorem j011_649 : Rect 3 34 32 33 1 1561 :=
  horiz r011_608 r011_609

theorem j011_650 : Rect 3 34 32 33 1561 3121 :=
  horiz r011_610 r011_611

theorem j011_651 : Rect 3 34 32 33 1 3121 :=
  horiz j011_649 j011_650

theorem j011_652 : Rect 3 34 32 33 3121 4681 :=
  horiz r011_612 r011_613

theorem j011_653 : Rect 3 34 32 33 4681 6242 :=
  horiz r011_614 r011_615

theorem j011_654 : Rect 3 34 32 33 3121 6242 :=
  horiz j011_652 j011_653

theorem j011_655 : Rect 3 34 32 33 1 6242 :=
  horiz j011_651 j011_654

theorem j011_656 : Rect 3 34 32 33 6242 7802 :=
  horiz r011_616 r011_617

theorem j011_657 : Rect 3 34 32 33 7802 9363 :=
  horiz r011_618 r011_619

theorem j011_658 : Rect 3 34 32 33 6242 9363 :=
  horiz j011_656 j011_657

theorem j011_659 : Rect 3 34 32 33 9363 10923 :=
  horiz r011_620 r011_621

theorem j011_660 : Rect 3 34 32 33 10923 12484 :=
  horiz r011_622 r011_623

theorem j011_661 : Rect 3 34 32 33 9363 12484 :=
  horiz j011_659 j011_660

theorem j011_662 : Rect 3 34 32 33 6242 12484 :=
  horiz j011_658 j011_661

theorem j011_663 : Rect 3 34 32 33 1 12484 :=
  horiz j011_655 j011_662

theorem b011_32_33 : Done 3 34 [⟨32,33,12483,0⟩] :=
  one (R := 12483) j011_663

theorem j011_665 : Rect 3 34 33 34 1 2850 :=
  horiz r011_624 r011_625

theorem j011_666 : Rect 3 34 33 34 2850 5700 :=
  horiz r011_626 r011_627

theorem j011_667 : Rect 3 34 33 34 1 5700 :=
  horiz j011_665 j011_666

theorem j011_668 : Rect 3 34 33 34 5700 8549 :=
  horiz r011_628 r011_629

theorem j011_669 : Rect 3 34 33 34 8549 11399 :=
  horiz r011_630 r011_631

theorem j011_670 : Rect 3 34 33 34 5700 11399 :=
  horiz j011_668 j011_669

theorem j011_671 : Rect 3 34 33 34 1 11399 :=
  horiz j011_667 j011_670

theorem b011_33_34 : Done 3 34 [⟨33,34,11398,0⟩] :=
  one (R := 11398) j011_671

theorem b011_32_34 : Done 3 34 [⟨32,33,12483,0⟩,⟨33,34,11398,0⟩] :=
  join b011_32_33 b011_33_34

theorem b011_31_34 : Done 3 34 [⟨31,32,13082,0⟩,⟨32,33,12483,0⟩,⟨33,34,11398,0⟩] :=
  join b011_31_32 b011_32_34

theorem b011_28_34 : Done 3 34 [⟨28,29,16802,0⟩,⟨29,30,15150,0⟩,⟨30,31,14411,0⟩,⟨31,32,13082,0⟩,⟨32,33,12483,0⟩,⟨33,34,11398,0⟩] :=
  join b011_28_31 b011_31_34

theorem b011_23_34 : Done 3 34 [⟨23,24,25190,0⟩,⟨24,25,23664,0⟩,⟨25,26,20987,0⟩,⟨26,27,19810,0⟩,⟨27,28,17727,0⟩,⟨28,29,16802,0⟩,⟨29,30,15150,0⟩,⟨30,31,14411,0⟩,⟨31,32,13082,0⟩,⟨32,33,12483,0⟩,⟨33,34,11398,0⟩] :=
  join b011_23_28 b011_28_34

theorem j011_677 : Rect 3 34 34 35 1 2727 :=
  horiz r011_632 r011_633

theorem j011_678 : Rect 3 34 34 35 2727 5454 :=
  horiz r011_634 r011_635

theorem j011_679 : Rect 3 34 34 35 1 5454 :=
  horiz j011_677 j011_678

theorem j011_680 : Rect 3 34 34 35 5454 8180 :=
  horiz r011_636 r011_637

theorem j011_681 : Rect 3 34 34 35 8180 10907 :=
  horiz r011_638 r011_639

theorem j011_682 : Rect 3 34 34 35 5454 10907 :=
  horiz j011_680 j011_681

theorem j011_683 : Rect 3 34 34 35 1 10907 :=
  horiz j011_679 j011_682

theorem b011_34_35 : Done 3 34 [⟨34,35,10906,0⟩] :=
  one (R := 10906) j011_683

theorem j011_685 : Rect 3 34 35 36 1 2503 :=
  horiz r011_640 r011_641

theorem j011_686 : Rect 3 34 35 36 2503 5006 :=
  horiz r011_642 r011_643

theorem j011_687 : Rect 3 34 35 36 1 5006 :=
  horiz j011_685 j011_686

theorem j011_688 : Rect 3 34 35 36 5006 7508 :=
  horiz r011_644 r011_645

theorem j011_689 : Rect 3 34 35 36 7508 10011 :=
  horiz r011_646 r011_647

theorem j011_690 : Rect 3 34 35 36 5006 10011 :=
  horiz j011_688 j011_689

theorem j011_691 : Rect 3 34 35 36 1 10011 :=
  horiz j011_687 j011_690

theorem b011_35_36 : Done 3 34 [⟨35,36,10010,0⟩] :=
  one (R := 10010) j011_691

theorem j011_693 : Rect 3 34 36 37 1 2401 :=
  horiz r011_648 r011_649

theorem j011_694 : Rect 3 34 36 37 2401 4801 :=
  horiz r011_650 r011_651

theorem j011_695 : Rect 3 34 36 37 1 4801 :=
  horiz j011_693 j011_694

theorem j011_696 : Rect 3 34 36 37 4801 7201 :=
  horiz r011_652 r011_653

theorem j011_697 : Rect 3 34 36 37 7201 9602 :=
  horiz r011_654 r011_655

theorem j011_698 : Rect 3 34 36 37 4801 9602 :=
  horiz j011_696 j011_697

theorem j011_699 : Rect 3 34 36 37 1 9602 :=
  horiz j011_695 j011_698

theorem b011_36_37 : Done 3 34 [⟨36,37,9601,0⟩] :=
  one (R := 9601) j011_699

theorem b011_35_37 : Done 3 34 [⟨35,36,10010,0⟩,⟨36,37,9601,0⟩] :=
  join b011_35_36 b011_36_37

theorem b011_34_37 : Done 3 34 [⟨34,35,10906,0⟩,⟨35,36,10010,0⟩,⟨36,37,9601,0⟩] :=
  join b011_34_35 b011_35_37

theorem j011_703 : Rect 3 34 37 38 1 2214 :=
  horiz r011_656 r011_657

theorem j011_704 : Rect 3 34 37 38 2214 4428 :=
  horiz r011_658 r011_659

theorem j011_705 : Rect 3 34 37 38 1 4428 :=
  horiz j011_703 j011_704

theorem j011_706 : Rect 3 34 37 38 4428 6641 :=
  horiz r011_660 r011_661

theorem j011_707 : Rect 3 34 37 38 6641 8855 :=
  horiz r011_662 r011_663

theorem j011_708 : Rect 3 34 37 38 4428 8855 :=
  horiz j011_706 j011_707

theorem j011_709 : Rect 3 34 37 38 1 8855 :=
  horiz j011_705 j011_708

theorem b011_37_38 : Done 3 34 [⟨37,38,8854,0⟩] :=
  one (R := 8854) j011_709

theorem j011_711 : Rect 3 34 38 39 1 2128 :=
  horiz r011_664 r011_665

theorem j011_712 : Rect 3 34 38 39 2128 4256 :=
  horiz r011_666 r011_667

theorem j011_713 : Rect 3 34 38 39 1 4256 :=
  horiz j011_711 j011_712

theorem j011_714 : Rect 3 34 38 39 4256 6384 :=
  horiz r011_668 r011_669

theorem j011_715 : Rect 3 34 38 39 6384 8512 :=
  horiz r011_670 r011_671

theorem j011_716 : Rect 3 34 38 39 4256 8512 :=
  horiz j011_714 j011_715

theorem j011_717 : Rect 3 34 38 39 1 8512 :=
  horiz j011_713 j011_716

theorem b011_38_39 : Done 3 34 [⟨38,39,8511,0⟩] :=
  one (R := 8511) j011_717

theorem j011_719 : Rect 3 34 39 40 1 1971 :=
  horiz r011_672 r011_673

theorem j011_720 : Rect 3 34 39 40 1971 3941 :=
  horiz r011_674 r011_675

theorem j011_721 : Rect 3 34 39 40 1 3941 :=
  horiz j011_719 j011_720

theorem j011_722 : Rect 3 34 39 40 3941 5911 :=
  horiz r011_676 r011_677

theorem j011_723 : Rect 3 34 39 40 5911 7882 :=
  horiz r011_678 r011_679

theorem j011_724 : Rect 3 34 39 40 3941 7882 :=
  horiz j011_722 j011_723

theorem j011_725 : Rect 3 34 39 40 1 7882 :=
  horiz j011_721 j011_724

theorem b011_39_40 : Done 3 34 [⟨39,40,7881,0⟩] :=
  one (R := 7881) j011_725

theorem b011_38_40 : Done 3 34 [⟨38,39,8511,0⟩,⟨39,40,7881,0⟩] :=
  join b011_38_39 b011_39_40

theorem b011_37_40 : Done 3 34 [⟨37,38,8854,0⟩,⟨38,39,8511,0⟩,⟨39,40,7881,0⟩] :=
  join b011_37_38 b011_38_40

theorem b011_34_40 : Done 3 34 [⟨34,35,10906,0⟩,⟨35,36,10010,0⟩,⟨36,37,9601,0⟩,⟨37,38,8854,0⟩,⟨38,39,8511,0⟩,⟨39,40,7881,0⟩] :=
  join b011_34_37 b011_37_40

theorem j011_730 : Rect 3 34 40 41 1 1898 :=
  horiz r011_680 r011_681

theorem j011_731 : Rect 3 34 40 41 1898 3796 :=
  horiz r011_682 r011_683

theorem j011_732 : Rect 3 34 40 41 1 3796 :=
  horiz j011_730 j011_731

theorem j011_733 : Rect 3 34 40 41 3796 5694 :=
  horiz r011_684 r011_685

theorem j011_734 : Rect 3 34 40 41 5694 7592 :=
  horiz r011_686 r011_687

theorem j011_735 : Rect 3 34 40 41 3796 7592 :=
  horiz j011_733 j011_734

theorem j011_736 : Rect 3 34 40 41 1 7592 :=
  horiz j011_732 j011_735

theorem b011_40_41 : Done 3 34 [⟨40,41,7591,0⟩] :=
  one (R := 7591) j011_736

theorem j011_738 : Rect 3 34 41 42 1 1764 :=
  horiz r011_688 r011_689

theorem j011_739 : Rect 3 34 41 42 1764 3528 :=
  horiz r011_690 r011_691

theorem j011_740 : Rect 3 34 41 42 1 3528 :=
  horiz j011_738 j011_739

theorem j011_741 : Rect 3 34 41 42 3528 5292 :=
  horiz r011_692 r011_693

theorem j011_742 : Rect 3 34 41 42 5292 7056 :=
  horiz r011_694 r011_695

theorem j011_743 : Rect 3 34 41 42 3528 7056 :=
  horiz j011_741 j011_742

theorem j011_744 : Rect 3 34 41 42 1 7056 :=
  horiz j011_740 j011_743

theorem b011_41_42 : Done 3 34 [⟨41,42,7055,0⟩] :=
  one (R := 7055) j011_744

theorem j011_746 : Rect 3 34 42 43 1 1702 :=
  horiz r011_696 r011_697

theorem j011_747 : Rect 3 34 42 43 1702 3404 :=
  horiz r011_698 r011_699

theorem j011_748 : Rect 3 34 42 43 1 3404 :=
  horiz j011_746 j011_747

theorem j011_749 : Rect 3 34 42 43 3404 5106 :=
  horiz r011_700 r011_701

theorem j011_750 : Rect 3 34 42 43 5106 6808 :=
  horiz r011_702 r011_703

theorem j011_751 : Rect 3 34 42 43 3404 6808 :=
  horiz j011_749 j011_750

theorem j011_752 : Rect 3 34 42 43 1 6808 :=
  horiz j011_748 j011_751

theorem b011_42_43 : Done 3 34 [⟨42,43,6807,0⟩] :=
  one (R := 6807) j011_752

theorem b011_41_43 : Done 3 34 [⟨41,42,7055,0⟩,⟨42,43,6807,0⟩] :=
  join b011_41_42 b011_42_43

theorem b011_40_43 : Done 3 34 [⟨40,41,7591,0⟩,⟨41,42,7055,0⟩,⟨42,43,6807,0⟩] :=
  join b011_40_41 b011_41_43

theorem j011_756 : Rect 3 34 43 44 1 1588 :=
  horiz r011_704 r011_705

theorem j011_757 : Rect 3 34 43 44 1588 3175 :=
  horiz r011_706 r011_707

theorem j011_758 : Rect 3 34 43 44 1 3175 :=
  horiz j011_756 j011_757

theorem j011_759 : Rect 3 34 43 44 3175 4762 :=
  horiz r011_708 r011_709

theorem j011_760 : Rect 3 34 43 44 4762 6350 :=
  horiz r011_710 r011_711

theorem j011_761 : Rect 3 34 43 44 3175 6350 :=
  horiz j011_759 j011_760

theorem j011_762 : Rect 3 34 43 44 1 6350 :=
  horiz j011_758 j011_761

theorem b011_43_44 : Done 3 34 [⟨43,44,6349,0⟩] :=
  one (R := 6349) j011_762

theorem j011_764 : Rect 3 34 44 45 1 3069 :=
  horiz r011_712 r011_713

theorem j011_765 : Rect 3 34 44 45 3069 6137 :=
  horiz r011_714 r011_715

theorem j011_766 : Rect 3 34 44 45 1 6137 :=
  horiz j011_764 j011_765

theorem b011_44_45 : Done 3 34 [⟨44,45,6136,0⟩] :=
  one (R := 6136) j011_766

theorem j011_768 : Rect 3 34 45 46 1 2871 :=
  horiz r011_716 r011_717

theorem j011_769 : Rect 3 34 45 46 2871 5741 :=
  horiz r011_718 r011_719

theorem j011_770 : Rect 3 34 45 46 1 5741 :=
  horiz j011_768 j011_769

theorem b011_45_46 : Done 3 34 [⟨45,46,5740,0⟩] :=
  one (R := 5740) j011_770

theorem b011_44_46 : Done 3 34 [⟨44,45,6136,0⟩,⟨45,46,5740,0⟩] :=
  join b011_44_45 b011_45_46

theorem b011_43_46 : Done 3 34 [⟨43,44,6349,0⟩,⟨44,45,6136,0⟩,⟨45,46,5740,0⟩] :=
  join b011_43_44 b011_44_46

theorem b011_40_46 : Done 3 34 [⟨40,41,7591,0⟩,⟨41,42,7055,0⟩,⟨42,43,6807,0⟩,⟨43,44,6349,0⟩,⟨44,45,6136,0⟩,⟨45,46,5740,0⟩] :=
  join b011_40_43 b011_43_46

theorem b011_34_46 : Done 3 34 [⟨34,35,10906,0⟩,⟨35,36,10010,0⟩,⟨36,37,9601,0⟩,⟨37,38,8854,0⟩,⟨38,39,8511,0⟩,⟨39,40,7881,0⟩,⟨40,41,7591,0⟩,⟨41,42,7055,0⟩,⟨42,43,6807,0⟩,⟨43,44,6349,0⟩,⟨44,45,6136,0⟩,⟨45,46,5740,0⟩] :=
  join b011_34_40 b011_40_46

theorem b011_23_46 : Done 3 34 [⟨23,24,25190,0⟩,⟨24,25,23664,0⟩,⟨25,26,20987,0⟩,⟨26,27,19810,0⟩,⟨27,28,17727,0⟩,⟨28,29,16802,0⟩,⟨29,30,15150,0⟩,⟨30,31,14411,0⟩,⟨31,32,13082,0⟩,⟨32,33,12483,0⟩,⟨33,34,11398,0⟩,⟨34,35,10906,0⟩,⟨35,36,10010,0⟩,⟨36,37,9601,0⟩,⟨37,38,8854,0⟩,⟨38,39,8511,0⟩,⟨39,40,7881,0⟩,⟨40,41,7591,0⟩,⟨41,42,7055,0⟩,⟨42,43,6807,0⟩,⟨43,44,6349,0⟩,⟨44,45,6136,0⟩,⟨45,46,5740,0⟩] :=
  join b011_23_34 b011_34_46

theorem b011_0_46 : Done 3 34 [⟨0,1,368609688,741455⟩,⟨1,2,9860166,331588⟩,⟨2,3,4624834,280243⟩,⟨3,4,1672758,223557⟩,⟨4,5,1148667,205642⟩,⟨5,6,628140,179829⟩,⟨6,7,489070,170101⟩,⟨7,8,318184,154603⟩,⟨8,9,263755,148290⟩,⟨9,10,188873,137684⟩,⟨10,11,162555,133168⟩,⟨11,12,123712,125328⟩,⟨12,13,109172,121894⟩,⟨13,14,86656,0⟩,⟨14,15,77850,0⟩,⟨15,16,63730,0⟩,⟨16,17,58026,0⟩,⟨17,18,48634,0⟩,⟨18,19,44745,0⟩,⟨19,20,38207,0⟩,⟨20,21,35446,0⟩,⟨21,22,30726,0⟩,⟨22,23,28701,0⟩,⟨23,24,25190,0⟩,⟨24,25,23664,0⟩,⟨25,26,20987,0⟩,⟨26,27,19810,0⟩,⟨27,28,17727,0⟩,⟨28,29,16802,0⟩,⟨29,30,15150,0⟩,⟨30,31,14411,0⟩,⟨31,32,13082,0⟩,⟨32,33,12483,0⟩,⟨33,34,11398,0⟩,⟨34,35,10906,0⟩,⟨35,36,10010,0⟩,⟨36,37,9601,0⟩,⟨37,38,8854,0⟩,⟨38,39,8511,0⟩,⟨39,40,7881,0⟩,⟨40,41,7591,0⟩,⟨41,42,7055,0⟩,⟨42,43,6807,0⟩,⟨43,44,6349,0⟩,⟨44,45,6136,0⟩,⟨45,46,5740,0⟩] :=
  join b011_0_23 b011_23_46

theorem j011_778 : Rect 3 34 46 47 1 2779 :=
  horiz r011_720 r011_721

theorem j011_779 : Rect 3 34 46 47 2779 5557 :=
  horiz r011_722 r011_723

theorem j011_780 : Rect 3 34 46 47 1 5557 :=
  horiz j011_778 j011_779

theorem b011_46_47 : Done 3 34 [⟨46,47,5556,0⟩] :=
  one (R := 5556) j011_780

theorem j011_782 : Rect 3 34 47 48 1 2607 :=
  horiz r011_724 r011_725

theorem j011_783 : Rect 3 34 47 48 2607 5213 :=
  horiz r011_726 r011_727

theorem j011_784 : Rect 3 34 47 48 1 5213 :=
  horiz j011_782 j011_783

theorem b011_47_48 : Done 3 34 [⟨47,48,5212,0⟩] :=
  one (R := 5212) j011_784

theorem b011_46_48 : Done 3 34 [⟨46,47,5556,0⟩,⟨47,48,5212,0⟩] :=
  join b011_46_47 b011_47_48

theorem j011_787 : Rect 3 34 48 49 1 2527 :=
  horiz r011_728 r011_729

theorem j011_788 : Rect 3 34 48 49 2527 5053 :=
  horiz r011_730 r011_731

theorem j011_789 : Rect 3 34 48 49 1 5053 :=
  horiz j011_787 j011_788

theorem b011_48_49 : Done 3 34 [⟨48,49,5052,0⟩] :=
  one (R := 5052) j011_789

theorem j011_791 : Rect 3 34 49 50 1 2377 :=
  horiz r011_732 r011_733

theorem j011_792 : Rect 3 34 49 50 2377 4753 :=
  horiz r011_734 r011_735

theorem j011_793 : Rect 3 34 49 50 1 4753 :=
  horiz j011_791 j011_792

theorem b011_49_50 : Done 3 34 [⟨49,50,4752,0⟩] :=
  one (R := 4752) j011_793

theorem j011_795 : Rect 3 34 50 51 1 2306 :=
  horiz r011_736 r011_737

theorem j011_796 : Rect 3 34 50 51 2306 4612 :=
  horiz r011_738 r011_739

theorem j011_797 : Rect 3 34 50 51 1 4612 :=
  horiz j011_795 j011_796

theorem b011_50_51 : Done 3 34 [⟨50,51,4611,0⟩] :=
  one (R := 4611) j011_797

theorem b011_49_51 : Done 3 34 [⟨49,50,4752,0⟩,⟨50,51,4611,0⟩] :=
  join b011_49_50 b011_50_51

theorem b011_48_51 : Done 3 34 [⟨48,49,5052,0⟩,⟨49,50,4752,0⟩,⟨50,51,4611,0⟩] :=
  join b011_48_49 b011_49_51

theorem b011_46_51 : Done 3 34 [⟨46,47,5556,0⟩,⟨47,48,5212,0⟩,⟨48,49,5052,0⟩,⟨49,50,4752,0⟩,⟨50,51,4611,0⟩] :=
  join b011_46_48 b011_48_51

theorem j011_802 : Rect 3 34 51 52 1 2175 :=
  horiz r011_740 r011_741

theorem j011_803 : Rect 3 34 51 52 2175 4349 :=
  horiz r011_742 r011_743

theorem j011_804 : Rect 3 34 51 52 1 4349 :=
  horiz j011_802 j011_803

theorem b011_51_52 : Done 3 34 [⟨51,52,4348,0⟩] :=
  one (R := 4348) j011_804

theorem j011_806 : Rect 3 34 52 53 1 2113 :=
  horiz r011_744 r011_745

theorem j011_807 : Rect 3 34 52 53 2113 4225 :=
  horiz r011_746 r011_747

theorem j011_808 : Rect 3 34 52 53 1 4225 :=
  horiz j011_806 j011_807

theorem b011_52_53 : Done 3 34 [⟨52,53,4224,0⟩] :=
  one (R := 4224) j011_808

theorem j011_810 : Rect 3 34 53 54 1 1997 :=
  horiz r011_748 r011_749

theorem j011_811 : Rect 3 34 53 54 1997 3993 :=
  horiz r011_750 r011_751

theorem j011_812 : Rect 3 34 53 54 1 3993 :=
  horiz j011_810 j011_811

theorem b011_53_54 : Done 3 34 [⟨53,54,3992,0⟩] :=
  one (R := 3992) j011_812

theorem b011_52_54 : Done 3 34 [⟨52,53,4224,0⟩,⟨53,54,3992,0⟩] :=
  join b011_52_53 b011_53_54

theorem b011_51_54 : Done 3 34 [⟨51,52,4348,0⟩,⟨52,53,4224,0⟩,⟨53,54,3992,0⟩] :=
  join b011_51_52 b011_52_54

theorem j011_816 : Rect 3 34 54 55 1 1942 :=
  horiz r011_752 r011_753

theorem j011_817 : Rect 3 34 54 55 1942 3883 :=
  horiz r011_754 r011_755

theorem j011_818 : Rect 3 34 54 55 1 3883 :=
  horiz j011_816 j011_817

theorem b011_54_55 : Done 3 34 [⟨54,55,3882,0⟩] :=
  one (R := 3882) j011_818

theorem j011_820 : Rect 3 34 55 56 1 1839 :=
  horiz r011_756 r011_757

theorem j011_821 : Rect 3 34 55 56 1839 3677 :=
  horiz r011_758 r011_759

theorem j011_822 : Rect 3 34 55 56 1 3677 :=
  horiz j011_820 j011_821

theorem b011_55_56 : Done 3 34 [⟨55,56,3676,0⟩] :=
  one (R := 3676) j011_822

theorem j011_824 : Rect 3 34 56 57 1 1790 :=
  horiz r011_760 r011_761

theorem j011_825 : Rect 3 34 56 57 1790 3580 :=
  horiz r011_762 r011_763

theorem j011_826 : Rect 3 34 56 57 1 3580 :=
  horiz j011_824 j011_825

theorem b011_56_57 : Done 3 34 [⟨56,57,3579,0⟩] :=
  one (R := 3579) j011_826

theorem b011_55_57 : Done 3 34 [⟨55,56,3676,0⟩,⟨56,57,3579,0⟩] :=
  join b011_55_56 b011_56_57

theorem b011_54_57 : Done 3 34 [⟨54,55,3882,0⟩,⟨55,56,3676,0⟩,⟨56,57,3579,0⟩] :=
  join b011_54_55 b011_55_57

theorem b011_51_57 : Done 3 34 [⟨51,52,4348,0⟩,⟨52,53,4224,0⟩,⟨53,54,3992,0⟩,⟨54,55,3882,0⟩,⟨55,56,3676,0⟩,⟨56,57,3579,0⟩] :=
  join b011_51_54 b011_54_57

theorem b011_46_57 : Done 3 34 [⟨46,47,5556,0⟩,⟨47,48,5212,0⟩,⟨48,49,5052,0⟩,⟨49,50,4752,0⟩,⟨50,51,4611,0⟩,⟨51,52,4348,0⟩,⟨52,53,4224,0⟩,⟨53,54,3992,0⟩,⟨54,55,3882,0⟩,⟨55,56,3676,0⟩,⟨56,57,3579,0⟩] :=
  join b011_46_51 b011_51_57

theorem j011_832 : Rect 3 34 57 58 1 1698 :=
  horiz r011_764 r011_765

theorem j011_833 : Rect 3 34 57 58 1698 3396 :=
  horiz r011_766 r011_767

theorem j011_834 : Rect 3 34 57 58 1 3396 :=
  horiz j011_832 j011_833

theorem b011_57_58 : Done 3 34 [⟨57,58,3395,0⟩] :=
  one (R := 3395) j011_834

theorem j011_836 : Rect 3 34 58 59 1 1655 :=
  horiz r011_768 r011_769

theorem j011_837 : Rect 3 34 58 59 1655 3310 :=
  horiz r011_770 r011_771

theorem j011_838 : Rect 3 34 58 59 1 3310 :=
  horiz j011_836 j011_837

theorem b011_58_59 : Done 3 34 [⟨58,59,3309,0⟩] :=
  one (R := 3309) j011_838

theorem j011_840 : Rect 3 34 59 60 1 1573 :=
  horiz r011_772 r011_773

theorem j011_841 : Rect 3 34 59 60 1573 3146 :=
  horiz r011_774 r011_775

theorem j011_842 : Rect 3 34 59 60 1 3146 :=
  horiz j011_840 j011_841

theorem b011_59_60 : Done 3 34 [⟨59,60,3145,0⟩] :=
  one (R := 3145) j011_842

theorem b011_58_60 : Done 3 34 [⟨58,59,3309,0⟩,⟨59,60,3145,0⟩] :=
  join b011_58_59 b011_59_60

theorem b011_57_60 : Done 3 34 [⟨57,58,3395,0⟩,⟨58,59,3309,0⟩,⟨59,60,3145,0⟩] :=
  join b011_57_58 b011_58_60

theorem j011_846 : Rect 3 34 60 61 1 3068 :=
  horiz r011_776 r011_777

theorem b011_60_61 : Done 3 34 [⟨60,61,3067,0⟩] :=
  one (R := 3067) j011_846

theorem j011_848 : Rect 3 34 61 62 1 2921 :=
  horiz r011_778 r011_779

theorem b011_61_62 : Done 3 34 [⟨61,62,2920,0⟩] :=
  one (R := 2920) j011_848

theorem j011_850 : Rect 3 34 62 63 1 2851 :=
  horiz r011_780 r011_781

theorem b011_62_63 : Done 3 34 [⟨62,63,2850,0⟩] :=
  one (R := 2850) j011_850

theorem b011_61_63 : Done 3 34 [⟨61,62,2920,0⟩,⟨62,63,2850,0⟩] :=
  join b011_61_62 b011_62_63

theorem b011_60_63 : Done 3 34 [⟨60,61,3067,0⟩,⟨61,62,2920,0⟩,⟨62,63,2850,0⟩] :=
  join b011_60_61 b011_61_63

theorem b011_57_63 : Done 3 34 [⟨57,58,3395,0⟩,⟨58,59,3309,0⟩,⟨59,60,3145,0⟩,⟨60,61,3067,0⟩,⟨61,62,2920,0⟩,⟨62,63,2850,0⟩] :=
  join b011_57_60 b011_60_63

theorem j011_855 : Rect 3 34 63 64 1 2718 :=
  horiz r011_782 r011_783

theorem b011_63_64 : Done 3 34 [⟨63,64,2717,0⟩] :=
  one (R := 2717) j011_855

theorem j011_857 : Rect 3 34 64 65 1 2655 :=
  horiz r011_784 r011_785

theorem b011_64_65 : Done 3 34 [⟨64,65,2654,0⟩] :=
  one (R := 2654) j011_857

theorem j011_859 : Rect 3 34 65 66 1 2536 :=
  horiz r011_786 r011_787

theorem b011_65_66 : Done 3 34 [⟨65,66,2535,0⟩] :=
  one (R := 2535) j011_859

theorem b011_64_66 : Done 3 34 [⟨64,65,2654,0⟩,⟨65,66,2535,0⟩] :=
  join b011_64_65 b011_65_66

theorem b011_63_66 : Done 3 34 [⟨63,64,2717,0⟩,⟨64,65,2654,0⟩,⟨65,66,2535,0⟩] :=
  join b011_63_64 b011_64_66

theorem j011_863 : Rect 3 34 66 67 1 2479 :=
  horiz r011_788 r011_789

theorem b011_66_67 : Done 3 34 [⟨66,67,2478,0⟩] :=
  one (R := 2478) j011_863

theorem j011_865 : Rect 3 34 67 68 1 2370 :=
  horiz r011_790 r011_791

theorem b011_67_68 : Done 3 34 [⟨67,68,2369,0⟩] :=
  one (R := 2369) j011_865

theorem j011_867 : Rect 3 34 68 69 1 2319 :=
  horiz r011_792 r011_793

theorem b011_68_69 : Done 3 34 [⟨68,69,2318,0⟩] :=
  one (R := 2318) j011_867

theorem b011_67_69 : Done 3 34 [⟨67,68,2369,0⟩,⟨68,69,2318,0⟩] :=
  join b011_67_68 b011_68_69

theorem b011_66_69 : Done 3 34 [⟨66,67,2478,0⟩,⟨67,68,2369,0⟩,⟨68,69,2318,0⟩] :=
  join b011_66_67 b011_67_69

theorem b011_63_69 : Done 3 34 [⟨63,64,2717,0⟩,⟨64,65,2654,0⟩,⟨65,66,2535,0⟩,⟨66,67,2478,0⟩,⟨67,68,2369,0⟩,⟨68,69,2318,0⟩] :=
  join b011_63_66 b011_66_69

theorem b011_57_69 : Done 3 34 [⟨57,58,3395,0⟩,⟨58,59,3309,0⟩,⟨59,60,3145,0⟩,⟨60,61,3067,0⟩,⟨61,62,2920,0⟩,⟨62,63,2850,0⟩,⟨63,64,2717,0⟩,⟨64,65,2654,0⟩,⟨65,66,2535,0⟩,⟨66,67,2478,0⟩,⟨67,68,2369,0⟩,⟨68,69,2318,0⟩] :=
  join b011_57_63 b011_63_69

theorem b011_46_69 : Done 3 34 [⟨46,47,5556,0⟩,⟨47,48,5212,0⟩,⟨48,49,5052,0⟩,⟨49,50,4752,0⟩,⟨50,51,4611,0⟩,⟨51,52,4348,0⟩,⟨52,53,4224,0⟩,⟨53,54,3992,0⟩,⟨54,55,3882,0⟩,⟨55,56,3676,0⟩,⟨56,57,3579,0⟩,⟨57,58,3395,0⟩,⟨58,59,3309,0⟩,⟨59,60,3145,0⟩,⟨60,61,3067,0⟩,⟨61,62,2920,0⟩,⟨62,63,2850,0⟩,⟨63,64,2717,0⟩,⟨64,65,2654,0⟩,⟨65,66,2535,0⟩,⟨66,67,2478,0⟩,⟨67,68,2369,0⟩,⟨68,69,2318,0⟩] :=
  join b011_46_57 b011_57_69

theorem j011_874 : Rect 3 34 69 70 1 2220 :=
  horiz r011_794 r011_795

theorem b011_69_70 : Done 3 34 [⟨69,70,2219,0⟩] :=
  one (R := 2219) j011_874

theorem j011_876 : Rect 3 34 70 71 1 2173 :=
  horiz r011_796 r011_797

theorem b011_70_71 : Done 3 34 [⟨70,71,2172,0⟩] :=
  one (R := 2172) j011_876

theorem j011_878 : Rect 3 34 71 72 1 2083 :=
  horiz r011_798 r011_799

theorem b011_71_72 : Done 3 34 [⟨71,72,2082,0⟩] :=
  one (R := 2082) j011_878

theorem b011_70_72 : Done 3 34 [⟨70,71,2172,0⟩,⟨71,72,2082,0⟩] :=
  join b011_70_71 b011_71_72

theorem b011_69_72 : Done 3 34 [⟨69,70,2219,0⟩,⟨70,71,2172,0⟩,⟨71,72,2082,0⟩] :=
  join b011_69_70 b011_70_72

theorem j011_882 : Rect 3 34 72 73 1 2040 :=
  horiz r011_800 r011_801

theorem b011_72_73 : Done 3 34 [⟨72,73,2039,0⟩] :=
  one (R := 2039) j011_882

theorem j011_884 : Rect 3 34 73 74 1 1958 :=
  horiz r011_802 r011_803

theorem b011_73_74 : Done 3 34 [⟨73,74,1957,0⟩] :=
  one (R := 1957) j011_884

theorem j011_886 : Rect 3 34 74 75 1 1919 :=
  horiz r011_804 r011_805

theorem b011_74_75 : Done 3 34 [⟨74,75,1918,0⟩] :=
  one (R := 1918) j011_886

theorem b011_73_75 : Done 3 34 [⟨73,74,1957,0⟩,⟨74,75,1918,0⟩] :=
  join b011_73_74 b011_74_75

theorem b011_72_75 : Done 3 34 [⟨72,73,2039,0⟩,⟨73,74,1957,0⟩,⟨74,75,1918,0⟩] :=
  join b011_72_73 b011_73_75

theorem b011_69_75 : Done 3 34 [⟨69,70,2219,0⟩,⟨70,71,2172,0⟩,⟨71,72,2082,0⟩,⟨72,73,2039,0⟩,⟨73,74,1957,0⟩,⟨74,75,1918,0⟩] :=
  join b011_69_72 b011_72_75

theorem j011_891 : Rect 3 34 75 76 1 1843 :=
  horiz r011_806 r011_807

theorem b011_75_76 : Done 3 34 [⟨75,76,1842,0⟩] :=
  one (R := 1842) j011_891

theorem j011_893 : Rect 3 34 76 77 1 1807 :=
  horiz r011_808 r011_809

theorem b011_76_77 : Done 3 34 [⟨76,77,1806,0⟩] :=
  one (R := 1806) j011_893

theorem j011_895 : Rect 3 34 77 78 1 1738 :=
  horiz r011_810 r011_811

theorem b011_77_78 : Done 3 34 [⟨77,78,1737,0⟩] :=
  one (R := 1737) j011_895

theorem b011_76_78 : Done 3 34 [⟨76,77,1806,0⟩,⟨77,78,1737,0⟩] :=
  join b011_76_77 b011_77_78

theorem b011_75_78 : Done 3 34 [⟨75,76,1842,0⟩,⟨76,77,1806,0⟩,⟨77,78,1737,0⟩] :=
  join b011_75_76 b011_76_78

theorem j011_899 : Rect 3 34 78 79 1 1705 :=
  horiz r011_812 r011_813

theorem b011_78_79 : Done 3 34 [⟨78,79,1704,0⟩] :=
  one (R := 1704) j011_899

theorem j011_901 : Rect 3 34 79 80 1 1642 :=
  horiz r011_814 r011_815

theorem b011_79_80 : Done 3 34 [⟨79,80,1641,0⟩] :=
  one (R := 1641) j011_901

theorem j011_903 : Rect 3 34 80 81 1 1611 :=
  horiz r011_816 r011_817

theorem b011_80_81 : Done 3 34 [⟨80,81,1610,0⟩] :=
  one (R := 1610) j011_903

theorem b011_79_81 : Done 3 34 [⟨79,80,1641,0⟩,⟨80,81,1610,0⟩] :=
  join b011_79_80 b011_80_81

theorem b011_78_81 : Done 3 34 [⟨78,79,1704,0⟩,⟨79,80,1641,0⟩,⟨80,81,1610,0⟩] :=
  join b011_78_79 b011_79_81

theorem b011_75_81 : Done 3 34 [⟨75,76,1842,0⟩,⟨76,77,1806,0⟩,⟨77,78,1737,0⟩,⟨78,79,1704,0⟩,⟨79,80,1641,0⟩,⟨80,81,1610,0⟩] :=
  join b011_75_78 b011_78_81

theorem b011_69_81 : Done 3 34 [⟨69,70,2219,0⟩,⟨70,71,2172,0⟩,⟨71,72,2082,0⟩,⟨72,73,2039,0⟩,⟨73,74,1957,0⟩,⟨74,75,1918,0⟩,⟨75,76,1842,0⟩,⟨76,77,1806,0⟩,⟨77,78,1737,0⟩,⟨78,79,1704,0⟩,⟨79,80,1641,0⟩,⟨80,81,1610,0⟩] :=
  join b011_69_75 b011_75_81

theorem j011_909 : Rect 3 34 81 82 1 1553 :=
  horiz r011_818 r011_819

theorem b011_81_82 : Done 3 34 [⟨81,82,1552,0⟩] :=
  one (R := 1552) j011_909

theorem b011_82_83 : Done 3 34 [⟨82,83,1524,0⟩] :=
  one (R := 1524) r011_820

theorem b011_83_84 : Done 3 34 [⟨83,84,1469,0⟩] :=
  one (R := 1469) r011_821

theorem b011_82_84 : Done 3 34 [⟨82,83,1524,0⟩,⟨83,84,1469,0⟩] :=
  join b011_82_83 b011_83_84

theorem b011_81_84 : Done 3 34 [⟨81,82,1552,0⟩,⟨82,83,1524,0⟩,⟨83,84,1469,0⟩] :=
  join b011_81_82 b011_82_84

theorem b011_84_85 : Done 3 34 [⟨84,85,1443,0⟩] :=
  one (R := 1443) r011_822

theorem b011_85_86 : Done 3 34 [⟨85,86,1393,0⟩] :=
  one (R := 1393) r011_823

theorem b011_86_87 : Done 3 34 [⟨86,87,1369,0⟩] :=
  one (R := 1369) r011_824

theorem b011_85_87 : Done 3 34 [⟨85,86,1393,0⟩,⟨86,87,1369,0⟩] :=
  join b011_85_86 b011_86_87

theorem b011_84_87 : Done 3 34 [⟨84,85,1443,0⟩,⟨85,86,1393,0⟩,⟨86,87,1369,0⟩] :=
  join b011_84_85 b011_85_87

theorem b011_81_87 : Done 3 34 [⟨81,82,1552,0⟩,⟨82,83,1524,0⟩,⟨83,84,1469,0⟩,⟨84,85,1443,0⟩,⟨85,86,1393,0⟩,⟨86,87,1369,0⟩] :=
  join b011_81_84 b011_84_87

theorem b011_87_88 : Done 3 34 [⟨87,88,1323,0⟩] :=
  one (R := 1323) r011_825

theorem b011_88_89 : Done 3 34 [⟨88,89,1300,0⟩] :=
  one (R := 1300) r011_826

theorem b011_89_90 : Done 3 34 [⟨89,90,1257,0⟩] :=
  one (R := 1257) r011_827

theorem b011_88_90 : Done 3 34 [⟨88,89,1300,0⟩,⟨89,90,1257,0⟩] :=
  join b011_88_89 b011_89_90

theorem b011_87_90 : Done 3 34 [⟨87,88,1323,0⟩,⟨88,89,1300,0⟩,⟨89,90,1257,0⟩] :=
  join b011_87_88 b011_88_90

theorem b011_90_91 : Done 3 34 [⟨90,91,1237,0⟩] :=
  one (R := 1237) r011_828

theorem b011_91_92 : Done 3 34 [⟨91,92,1196,0⟩] :=
  one (R := 1196) r011_829

theorem b011_92_93 : Done 3 34 [⟨92,93,1177,0⟩] :=
  one (R := 1177) r011_830

theorem b011_91_93 : Done 3 34 [⟨91,92,1196,0⟩,⟨92,93,1177,0⟩] :=
  join b011_91_92 b011_92_93

theorem b011_90_93 : Done 3 34 [⟨90,91,1237,0⟩,⟨91,92,1196,0⟩,⟨92,93,1177,0⟩] :=
  join b011_90_91 b011_91_93

theorem b011_87_93 : Done 3 34 [⟨87,88,1323,0⟩,⟨88,89,1300,0⟩,⟨89,90,1257,0⟩,⟨90,91,1237,0⟩,⟨91,92,1196,0⟩,⟨92,93,1177,0⟩] :=
  join b011_87_90 b011_90_93

theorem b011_81_93 : Done 3 34 [⟨81,82,1552,0⟩,⟨82,83,1524,0⟩,⟨83,84,1469,0⟩,⟨84,85,1443,0⟩,⟨85,86,1393,0⟩,⟨86,87,1369,0⟩,⟨87,88,1323,0⟩,⟨88,89,1300,0⟩,⟨89,90,1257,0⟩,⟨90,91,1237,0⟩,⟨91,92,1196,0⟩,⟨92,93,1177,0⟩] :=
  join b011_81_87 b011_87_93

theorem b011_69_93 : Done 3 34 [⟨69,70,2219,0⟩,⟨70,71,2172,0⟩,⟨71,72,2082,0⟩,⟨72,73,2039,0⟩,⟨73,74,1957,0⟩,⟨74,75,1918,0⟩,⟨75,76,1842,0⟩,⟨76,77,1806,0⟩,⟨77,78,1737,0⟩,⟨78,79,1704,0⟩,⟨79,80,1641,0⟩,⟨80,81,1610,0⟩,⟨81,82,1552,0⟩,⟨82,83,1524,0⟩,⟨83,84,1469,0⟩,⟨84,85,1443,0⟩,⟨85,86,1393,0⟩,⟨86,87,1369,0⟩,⟨87,88,1323,0⟩,⟨88,89,1300,0⟩,⟨89,90,1257,0⟩,⟨90,91,1237,0⟩,⟨91,92,1196,0⟩,⟨92,93,1177,0⟩] :=
  join b011_69_81 b011_81_93

theorem b011_46_93 : Done 3 34 [⟨46,47,5556,0⟩,⟨47,48,5212,0⟩,⟨48,49,5052,0⟩,⟨49,50,4752,0⟩,⟨50,51,4611,0⟩,⟨51,52,4348,0⟩,⟨52,53,4224,0⟩,⟨53,54,3992,0⟩,⟨54,55,3882,0⟩,⟨55,56,3676,0⟩,⟨56,57,3579,0⟩,⟨57,58,3395,0⟩,⟨58,59,3309,0⟩,⟨59,60,3145,0⟩,⟨60,61,3067,0⟩,⟨61,62,2920,0⟩,⟨62,63,2850,0⟩,⟨63,64,2717,0⟩,⟨64,65,2654,0⟩,⟨65,66,2535,0⟩,⟨66,67,2478,0⟩,⟨67,68,2369,0⟩,⟨68,69,2318,0⟩,⟨69,70,2219,0⟩,⟨70,71,2172,0⟩,⟨71,72,2082,0⟩,⟨72,73,2039,0⟩,⟨73,74,1957,0⟩,⟨74,75,1918,0⟩,⟨75,76,1842,0⟩,⟨76,77,1806,0⟩,⟨77,78,1737,0⟩,⟨78,79,1704,0⟩,⟨79,80,1641,0⟩,⟨80,81,1610,0⟩,⟨81,82,1552,0⟩,⟨82,83,1524,0⟩,⟨83,84,1469,0⟩,⟨84,85,1443,0⟩,⟨85,86,1393,0⟩,⟨86,87,1369,0⟩,⟨87,88,1323,0⟩,⟨88,89,1300,0⟩,⟨89,90,1257,0⟩,⟨90,91,1237,0⟩,⟨91,92,1196,0⟩,⟨92,93,1177,0⟩] :=
  join b011_46_69 b011_69_93

theorem b011_0_93 : Done 3 34 [⟨0,1,368609688,741455⟩,⟨1,2,9860166,331588⟩,⟨2,3,4624834,280243⟩,⟨3,4,1672758,223557⟩,⟨4,5,1148667,205642⟩,⟨5,6,628140,179829⟩,⟨6,7,489070,170101⟩,⟨7,8,318184,154603⟩,⟨8,9,263755,148290⟩,⟨9,10,188873,137684⟩,⟨10,11,162555,133168⟩,⟨11,12,123712,125328⟩,⟨12,13,109172,121894⟩,⟨13,14,86656,0⟩,⟨14,15,77850,0⟩,⟨15,16,63730,0⟩,⟨16,17,58026,0⟩,⟨17,18,48634,0⟩,⟨18,19,44745,0⟩,⟨19,20,38207,0⟩,⟨20,21,35446,0⟩,⟨21,22,30726,0⟩,⟨22,23,28701,0⟩,⟨23,24,25190,0⟩,⟨24,25,23664,0⟩,⟨25,26,20987,0⟩,⟨26,27,19810,0⟩,⟨27,28,17727,0⟩,⟨28,29,16802,0⟩,⟨29,30,15150,0⟩,⟨30,31,14411,0⟩,⟨31,32,13082,0⟩,⟨32,33,12483,0⟩,⟨33,34,11398,0⟩,⟨34,35,10906,0⟩,⟨35,36,10010,0⟩,⟨36,37,9601,0⟩,⟨37,38,8854,0⟩,⟨38,39,8511,0⟩,⟨39,40,7881,0⟩,⟨40,41,7591,0⟩,⟨41,42,7055,0⟩,⟨42,43,6807,0⟩,⟨43,44,6349,0⟩,⟨44,45,6136,0⟩,⟨45,46,5740,0⟩,⟨46,47,5556,0⟩,⟨47,48,5212,0⟩,⟨48,49,5052,0⟩,⟨49,50,4752,0⟩,⟨50,51,4611,0⟩,⟨51,52,4348,0⟩,⟨52,53,4224,0⟩,⟨53,54,3992,0⟩,⟨54,55,3882,0⟩,⟨55,56,3676,0⟩,⟨56,57,3579,0⟩,⟨57,58,3395,0⟩,⟨58,59,3309,0⟩,⟨59,60,3145,0⟩,⟨60,61,3067,0⟩,⟨61,62,2920,0⟩,⟨62,63,2850,0⟩,⟨63,64,2717,0⟩,⟨64,65,2654,0⟩,⟨65,66,2535,0⟩,⟨66,67,2478,0⟩,⟨67,68,2369,0⟩,⟨68,69,2318,0⟩,⟨69,70,2219,0⟩,⟨70,71,2172,0⟩,⟨71,72,2082,0⟩,⟨72,73,2039,0⟩,⟨73,74,1957,0⟩,⟨74,75,1918,0⟩,⟨75,76,1842,0⟩,⟨76,77,1806,0⟩,⟨77,78,1737,0⟩,⟨78,79,1704,0⟩,⟨79,80,1641,0⟩,⟨80,81,1610,0⟩,⟨81,82,1552,0⟩,⟨82,83,1524,0⟩,⟨83,84,1469,0⟩,⟨84,85,1443,0⟩,⟨85,86,1393,0⟩,⟨86,87,1369,0⟩,⟨87,88,1323,0⟩,⟨88,89,1300,0⟩,⟨89,90,1257,0⟩,⟨90,91,1237,0⟩,⟨91,92,1196,0⟩,⟨92,93,1177,0⟩] :=
  join b011_0_46 b011_46_93

theorem b011_93_94 : Done 3 34 [⟨93,94,1140,0⟩] :=
  one (R := 1140) r011_831

theorem b011_94_95 : Done 3 34 [⟨94,95,1122,0⟩] :=
  one (R := 1122) r011_832

theorem b011_93_95 : Done 3 34 [⟨93,94,1140,0⟩,⟨94,95,1122,0⟩] :=
  join b011_93_94 b011_94_95

theorem b011_95_96 : Done 3 34 [⟨95,96,1087,0⟩] :=
  one (R := 1087) r011_833

theorem b011_96_97 : Done 3 34 [⟨96,97,1070,0⟩] :=
  one (R := 1070) r011_834

theorem b011_97_98 : Done 3 34 [⟨97,98,1037,0⟩] :=
  one (R := 1037) r011_835

theorem b011_96_98 : Done 3 34 [⟨96,97,1070,0⟩,⟨97,98,1037,0⟩] :=
  join b011_96_97 b011_97_98

theorem b011_95_98 : Done 3 34 [⟨95,96,1087,0⟩,⟨96,97,1070,0⟩,⟨97,98,1037,0⟩] :=
  join b011_95_96 b011_96_98

theorem b011_93_98 : Done 3 34 [⟨93,94,1140,0⟩,⟨94,95,1122,0⟩,⟨95,96,1087,0⟩,⟨96,97,1070,0⟩,⟨97,98,1037,0⟩] :=
  join b011_93_95 b011_95_98

theorem b011_98_99 : Done 3 34 [⟨98,99,1022,0⟩] :=
  one (R := 1022) r011_836

theorem b011_99_100 : Done 3 34 [⟨99,100,991,0⟩] :=
  one (R := 991) r011_837

theorem b011_100_101 : Done 3 34 [⟨100,101,976,0⟩] :=
  one (R := 976) r011_838

theorem b011_99_101 : Done 3 34 [⟨99,100,991,0⟩,⟨100,101,976,0⟩] :=
  join b011_99_100 b011_100_101

theorem b011_98_101 : Done 3 34 [⟨98,99,1022,0⟩,⟨99,100,991,0⟩,⟨100,101,976,0⟩] :=
  join b011_98_99 b011_99_101

theorem b011_101_102 : Done 3 34 [⟨101,102,948,0⟩] :=
  one (R := 948) r011_839

theorem b011_102_103 : Done 3 34 [⟨102,103,934,0⟩] :=
  one (R := 934) r011_840

theorem b011_103_104 : Done 3 34 [⟨103,104,907,0⟩] :=
  one (R := 907) r011_841

theorem b011_102_104 : Done 3 34 [⟨102,103,934,0⟩,⟨103,104,907,0⟩] :=
  join b011_102_103 b011_103_104

theorem b011_101_104 : Done 3 34 [⟨101,102,948,0⟩,⟨102,103,934,0⟩,⟨103,104,907,0⟩] :=
  join b011_101_102 b011_102_104

theorem b011_98_104 : Done 3 34 [⟨98,99,1022,0⟩,⟨99,100,991,0⟩,⟨100,101,976,0⟩,⟨101,102,948,0⟩,⟨102,103,934,0⟩,⟨103,104,907,0⟩] :=
  join b011_98_101 b011_101_104

theorem b011_93_104 : Done 3 34 [⟨93,94,1140,0⟩,⟨94,95,1122,0⟩,⟨95,96,1087,0⟩,⟨96,97,1070,0⟩,⟨97,98,1037,0⟩,⟨98,99,1022,0⟩,⟨99,100,991,0⟩,⟨100,101,976,0⟩,⟨101,102,948,0⟩,⟨102,103,934,0⟩,⟨103,104,907,0⟩] :=
  join b011_93_98 b011_98_104

theorem b011_104_105 : Done 3 34 [⟨104,105,894,0⟩] :=
  one (R := 894) r011_842

theorem b011_105_106 : Done 3 34 [⟨105,106,869,0⟩] :=
  one (R := 869) r011_843

theorem b011_106_107 : Done 3 34 [⟨106,107,857,0⟩] :=
  one (R := 857) r011_844

theorem b011_105_107 : Done 3 34 [⟨105,106,869,0⟩,⟨106,107,857,0⟩] :=
  join b011_105_106 b011_106_107

theorem b011_104_107 : Done 3 34 [⟨104,105,894,0⟩,⟨105,106,869,0⟩,⟨106,107,857,0⟩] :=
  join b011_104_105 b011_105_107

theorem b011_107_108 : Done 3 34 [⟨107,108,833,0⟩] :=
  one (R := 833) r011_845

theorem b011_108_109 : Done 3 34 [⟨108,109,821,0⟩] :=
  one (R := 821) r011_846

theorem b011_109_110 : Done 3 34 [⟨109,110,799,0⟩] :=
  one (R := 799) r011_847

theorem b011_108_110 : Done 3 34 [⟨108,109,821,0⟩,⟨109,110,799,0⟩] :=
  join b011_108_109 b011_109_110

theorem b011_107_110 : Done 3 34 [⟨107,108,833,0⟩,⟨108,109,821,0⟩,⟨109,110,799,0⟩] :=
  join b011_107_108 b011_108_110

theorem b011_104_110 : Done 3 34 [⟨104,105,894,0⟩,⟨105,106,869,0⟩,⟨106,107,857,0⟩,⟨107,108,833,0⟩,⟨108,109,821,0⟩,⟨109,110,799,0⟩] :=
  join b011_104_107 b011_107_110

theorem b011_110_111 : Done 3 34 [⟨110,111,788,0⟩] :=
  one (R := 788) r011_848

theorem b011_111_112 : Done 3 34 [⟨111,112,767,0⟩] :=
  one (R := 767) r011_849

theorem b011_112_113 : Done 3 34 [⟨112,113,757,0⟩] :=
  one (R := 757) r011_850

theorem b011_111_113 : Done 3 34 [⟨111,112,767,0⟩,⟨112,113,757,0⟩] :=
  join b011_111_112 b011_112_113

theorem b011_110_113 : Done 3 34 [⟨110,111,788,0⟩,⟨111,112,767,0⟩,⟨112,113,757,0⟩] :=
  join b011_110_111 b011_111_113

theorem b011_113_114 : Done 3 34 [⟨113,114,737,0⟩] :=
  one (R := 737) r011_851

theorem b011_114_115 : Done 3 34 [⟨114,115,728,0⟩] :=
  one (R := 728) r011_852

theorem b011_115_116 : Done 3 34 [⟨115,116,709,0⟩] :=
  one (R := 709) r011_853

theorem b011_114_116 : Done 3 34 [⟨114,115,728,0⟩,⟨115,116,709,0⟩] :=
  join b011_114_115 b011_115_116

theorem b011_113_116 : Done 3 34 [⟨113,114,737,0⟩,⟨114,115,728,0⟩,⟨115,116,709,0⟩] :=
  join b011_113_114 b011_114_116

theorem b011_110_116 : Done 3 34 [⟨110,111,788,0⟩,⟨111,112,767,0⟩,⟨112,113,757,0⟩,⟨113,114,737,0⟩,⟨114,115,728,0⟩,⟨115,116,709,0⟩] :=
  join b011_110_113 b011_113_116

theorem b011_104_116 : Done 3 34 [⟨104,105,894,0⟩,⟨105,106,869,0⟩,⟨106,107,857,0⟩,⟨107,108,833,0⟩,⟨108,109,821,0⟩,⟨109,110,799,0⟩,⟨110,111,788,0⟩,⟨111,112,767,0⟩,⟨112,113,757,0⟩,⟨113,114,737,0⟩,⟨114,115,728,0⟩,⟨115,116,709,0⟩] :=
  join b011_104_110 b011_110_116

theorem b011_93_116 : Done 3 34 [⟨93,94,1140,0⟩,⟨94,95,1122,0⟩,⟨95,96,1087,0⟩,⟨96,97,1070,0⟩,⟨97,98,1037,0⟩,⟨98,99,1022,0⟩,⟨99,100,991,0⟩,⟨100,101,976,0⟩,⟨101,102,948,0⟩,⟨102,103,934,0⟩,⟨103,104,907,0⟩,⟨104,105,894,0⟩,⟨105,106,869,0⟩,⟨106,107,857,0⟩,⟨107,108,833,0⟩,⟨108,109,821,0⟩,⟨109,110,799,0⟩,⟨110,111,788,0⟩,⟨111,112,767,0⟩,⟨112,113,757,0⟩,⟨113,114,737,0⟩,⟨114,115,728,0⟩,⟨115,116,709,0⟩] :=
  join b011_93_104 b011_104_116

theorem b011_116_117 : Done 3 34 [⟨116,117,700,0⟩] :=
  one (R := 700) r011_854

theorem b011_117_118 : Done 3 34 [⟨117,118,682,0⟩] :=
  one (R := 682) r011_855

theorem b011_116_118 : Done 3 34 [⟨116,117,700,0⟩,⟨117,118,682,0⟩] :=
  join b011_116_117 b011_117_118

theorem b011_118_119 : Done 3 34 [⟨118,119,673,0⟩] :=
  one (R := 673) r011_856

theorem b011_119_120 : Done 3 34 [⟨119,120,657,0⟩] :=
  one (R := 657) r011_857

theorem b011_120_121 : Done 3 34 [⟨120,121,648,0⟩] :=
  one (R := 648) r011_858

theorem b011_119_121 : Done 3 34 [⟨119,120,657,0⟩,⟨120,121,648,0⟩] :=
  join b011_119_120 b011_120_121

theorem b011_118_121 : Done 3 34 [⟨118,119,673,0⟩,⟨119,120,657,0⟩,⟨120,121,648,0⟩] :=
  join b011_118_119 b011_119_121

theorem b011_116_121 : Done 3 34 [⟨116,117,700,0⟩,⟨117,118,682,0⟩,⟨118,119,673,0⟩,⟨119,120,657,0⟩,⟨120,121,648,0⟩] :=
  join b011_116_118 b011_118_121

theorem b011_121_122 : Done 3 34 [⟨121,122,633,0⟩] :=
  one (R := 633) r011_859

theorem b011_122_123 : Done 3 34 [⟨122,123,625,0⟩] :=
  one (R := 625) r011_860

theorem b011_123_124 : Done 3 34 [⟨123,124,610,0⟩] :=
  one (R := 610) r011_861

theorem b011_122_124 : Done 3 34 [⟨122,123,625,0⟩,⟨123,124,610,0⟩] :=
  join b011_122_123 b011_123_124

theorem b011_121_124 : Done 3 34 [⟨121,122,633,0⟩,⟨122,123,625,0⟩,⟨123,124,610,0⟩] :=
  join b011_121_122 b011_122_124

theorem b011_124_125 : Done 3 34 [⟨124,125,602,0⟩] :=
  one (R := 602) r011_862

theorem b011_125_126 : Done 3 34 [⟨125,126,588,0⟩] :=
  one (R := 588) r011_863

theorem b011_126_127 : Done 3 34 [⟨126,127,581,0⟩] :=
  one (R := 581) r011_864

theorem b011_125_127 : Done 3 34 [⟨125,126,588,0⟩,⟨126,127,581,0⟩] :=
  join b011_125_126 b011_126_127

theorem b011_124_127 : Done 3 34 [⟨124,125,602,0⟩,⟨125,126,588,0⟩,⟨126,127,581,0⟩] :=
  join b011_124_125 b011_125_127

theorem b011_121_127 : Done 3 34 [⟨121,122,633,0⟩,⟨122,123,625,0⟩,⟨123,124,610,0⟩,⟨124,125,602,0⟩,⟨125,126,588,0⟩,⟨126,127,581,0⟩] :=
  join b011_121_124 b011_124_127

theorem b011_116_127 : Done 3 34 [⟨116,117,700,0⟩,⟨117,118,682,0⟩,⟨118,119,673,0⟩,⟨119,120,657,0⟩,⟨120,121,648,0⟩,⟨121,122,633,0⟩,⟨122,123,625,0⟩,⟨123,124,610,0⟩,⟨124,125,602,0⟩,⟨125,126,588,0⟩,⟨126,127,581,0⟩] :=
  join b011_116_121 b011_121_127

theorem b011_127_128 : Done 3 34 [⟨127,128,568,0⟩] :=
  one (R := 568) r011_865

theorem b011_128_129 : Done 3 34 [⟨128,129,561,0⟩] :=
  one (R := 561) r011_866

theorem b011_129_130 : Done 3 34 [⟨129,130,548,0⟩] :=
  one (R := 548) r011_867

theorem b011_128_130 : Done 3 34 [⟨128,129,561,0⟩,⟨129,130,548,0⟩] :=
  join b011_128_129 b011_129_130

theorem b011_127_130 : Done 3 34 [⟨127,128,568,0⟩,⟨128,129,561,0⟩,⟨129,130,548,0⟩] :=
  join b011_127_128 b011_128_130

theorem b011_130_131 : Done 3 34 [⟨130,131,542,0⟩] :=
  one (R := 542) r011_868

theorem b011_131_132 : Done 3 34 [⟨131,132,529,0⟩] :=
  one (R := 529) r011_869

theorem b011_132_133 : Done 3 34 [⟨132,133,523,0⟩] :=
  one (R := 523) r011_870

theorem b011_131_133 : Done 3 34 [⟨131,132,529,0⟩,⟨132,133,523,0⟩] :=
  join b011_131_132 b011_132_133

theorem b011_130_133 : Done 3 34 [⟨130,131,542,0⟩,⟨131,132,529,0⟩,⟨132,133,523,0⟩] :=
  join b011_130_131 b011_131_133

theorem b011_127_133 : Done 3 34 [⟨127,128,568,0⟩,⟨128,129,561,0⟩,⟨129,130,548,0⟩,⟨130,131,542,0⟩,⟨131,132,529,0⟩,⟨132,133,523,0⟩] :=
  join b011_127_130 b011_130_133

theorem b011_133_134 : Done 3 34 [⟨133,134,512,0⟩] :=
  one (R := 512) r011_871

theorem b011_134_135 : Done 3 34 [⟨134,135,506,0⟩] :=
  one (R := 506) r011_872

theorem b011_135_136 : Done 3 34 [⟨135,136,495,0⟩] :=
  one (R := 495) r011_873

theorem b011_134_136 : Done 3 34 [⟨134,135,506,0⟩,⟨135,136,495,0⟩] :=
  join b011_134_135 b011_135_136

theorem b011_133_136 : Done 3 34 [⟨133,134,512,0⟩,⟨134,135,506,0⟩,⟨135,136,495,0⟩] :=
  join b011_133_134 b011_134_136

theorem b011_136_137 : Done 3 34 [⟨136,137,489,0⟩] :=
  one (R := 489) r011_874

theorem b011_137_138 : Done 3 34 [⟨137,138,479,0⟩] :=
  one (R := 479) r011_875

theorem b011_138_139 : Done 3 34 [⟨138,139,474,0⟩] :=
  one (R := 474) r011_876

theorem b011_137_139 : Done 3 34 [⟨137,138,479,0⟩,⟨138,139,474,0⟩] :=
  join b011_137_138 b011_138_139

theorem b011_136_139 : Done 3 34 [⟨136,137,489,0⟩,⟨137,138,479,0⟩,⟨138,139,474,0⟩] :=
  join b011_136_137 b011_137_139

theorem b011_133_139 : Done 3 34 [⟨133,134,512,0⟩,⟨134,135,506,0⟩,⟨135,136,495,0⟩,⟨136,137,489,0⟩,⟨137,138,479,0⟩,⟨138,139,474,0⟩] :=
  join b011_133_136 b011_136_139

theorem b011_127_139 : Done 3 34 [⟨127,128,568,0⟩,⟨128,129,561,0⟩,⟨129,130,548,0⟩,⟨130,131,542,0⟩,⟨131,132,529,0⟩,⟨132,133,523,0⟩,⟨133,134,512,0⟩,⟨134,135,506,0⟩,⟨135,136,495,0⟩,⟨136,137,489,0⟩,⟨137,138,479,0⟩,⟨138,139,474,0⟩] :=
  join b011_127_133 b011_133_139

theorem b011_116_139 : Done 3 34 [⟨116,117,700,0⟩,⟨117,118,682,0⟩,⟨118,119,673,0⟩,⟨119,120,657,0⟩,⟨120,121,648,0⟩,⟨121,122,633,0⟩,⟨122,123,625,0⟩,⟨123,124,610,0⟩,⟨124,125,602,0⟩,⟨125,126,588,0⟩,⟨126,127,581,0⟩,⟨127,128,568,0⟩,⟨128,129,561,0⟩,⟨129,130,548,0⟩,⟨130,131,542,0⟩,⟨131,132,529,0⟩,⟨132,133,523,0⟩,⟨133,134,512,0⟩,⟨134,135,506,0⟩,⟨135,136,495,0⟩,⟨136,137,489,0⟩,⟨137,138,479,0⟩,⟨138,139,474,0⟩] :=
  join b011_116_127 b011_127_139

theorem b011_93_139 : Done 3 34 [⟨93,94,1140,0⟩,⟨94,95,1122,0⟩,⟨95,96,1087,0⟩,⟨96,97,1070,0⟩,⟨97,98,1037,0⟩,⟨98,99,1022,0⟩,⟨99,100,991,0⟩,⟨100,101,976,0⟩,⟨101,102,948,0⟩,⟨102,103,934,0⟩,⟨103,104,907,0⟩,⟨104,105,894,0⟩,⟨105,106,869,0⟩,⟨106,107,857,0⟩,⟨107,108,833,0⟩,⟨108,109,821,0⟩,⟨109,110,799,0⟩,⟨110,111,788,0⟩,⟨111,112,767,0⟩,⟨112,113,757,0⟩,⟨113,114,737,0⟩,⟨114,115,728,0⟩,⟨115,116,709,0⟩,⟨116,117,700,0⟩,⟨117,118,682,0⟩,⟨118,119,673,0⟩,⟨119,120,657,0⟩,⟨120,121,648,0⟩,⟨121,122,633,0⟩,⟨122,123,625,0⟩,⟨123,124,610,0⟩,⟨124,125,602,0⟩,⟨125,126,588,0⟩,⟨126,127,581,0⟩,⟨127,128,568,0⟩,⟨128,129,561,0⟩,⟨129,130,548,0⟩,⟨130,131,542,0⟩,⟨131,132,529,0⟩,⟨132,133,523,0⟩,⟨133,134,512,0⟩,⟨134,135,506,0⟩,⟨135,136,495,0⟩,⟨136,137,489,0⟩,⟨137,138,479,0⟩,⟨138,139,474,0⟩] :=
  join b011_93_116 b011_116_139

theorem b011_139_140 : Done 3 34 [⟨139,140,464,0⟩] :=
  one (R := 464) r011_877

theorem b011_140_141 : Done 3 34 [⟨140,141,459,0⟩] :=
  one (R := 459) r011_878

theorem b011_139_141 : Done 3 34 [⟨139,140,464,0⟩,⟨140,141,459,0⟩] :=
  join b011_139_140 b011_140_141

theorem b011_141_142 : Done 3 34 [⟨141,142,449,0⟩] :=
  one (R := 449) r011_879

theorem b011_142_143 : Done 3 34 [⟨142,143,444,0⟩] :=
  one (R := 444) r011_880

theorem b011_143_144 : Done 3 34 [⟨143,144,435,0⟩] :=
  one (R := 435) r011_881

theorem b011_142_144 : Done 3 34 [⟨142,143,444,0⟩,⟨143,144,435,0⟩] :=
  join b011_142_143 b011_143_144

theorem b011_141_144 : Done 3 34 [⟨141,142,449,0⟩,⟨142,143,444,0⟩,⟨143,144,435,0⟩] :=
  join b011_141_142 b011_142_144

theorem b011_139_144 : Done 3 34 [⟨139,140,464,0⟩,⟨140,141,459,0⟩,⟨141,142,449,0⟩,⟨142,143,444,0⟩,⟨143,144,435,0⟩] :=
  join b011_139_141 b011_141_144

theorem b011_144_145 : Done 3 34 [⟨144,145,430,0⟩] :=
  one (R := 430) r011_882

theorem b011_145_146 : Done 3 34 [⟨145,146,422,0⟩] :=
  one (R := 422) r011_883

theorem b011_146_147 : Done 3 34 [⟨146,147,417,0⟩] :=
  one (R := 417) r011_884

theorem b011_145_147 : Done 3 34 [⟨145,146,422,0⟩,⟨146,147,417,0⟩] :=
  join b011_145_146 b011_146_147

theorem b011_144_147 : Done 3 34 [⟨144,145,430,0⟩,⟨145,146,422,0⟩,⟨146,147,417,0⟩] :=
  join b011_144_145 b011_145_147

theorem b011_147_148 : Done 3 34 [⟨147,148,409,0⟩] :=
  one (R := 409) r011_885

theorem b011_148_149 : Done 3 34 [⟨148,149,405,0⟩] :=
  one (R := 405) r011_886

theorem b011_149_150 : Done 3 34 [⟨149,150,397,0⟩] :=
  one (R := 397) r011_887

theorem b011_148_150 : Done 3 34 [⟨148,149,405,0⟩,⟨149,150,397,0⟩] :=
  join b011_148_149 b011_149_150

theorem b011_147_150 : Done 3 34 [⟨147,148,409,0⟩,⟨148,149,405,0⟩,⟨149,150,397,0⟩] :=
  join b011_147_148 b011_148_150

theorem b011_144_150 : Done 3 34 [⟨144,145,430,0⟩,⟨145,146,422,0⟩,⟨146,147,417,0⟩,⟨147,148,409,0⟩,⟨148,149,405,0⟩,⟨149,150,397,0⟩] :=
  join b011_144_147 b011_147_150

theorem b011_139_150 : Done 3 34 [⟨139,140,464,0⟩,⟨140,141,459,0⟩,⟨141,142,449,0⟩,⟨142,143,444,0⟩,⟨143,144,435,0⟩,⟨144,145,430,0⟩,⟨145,146,422,0⟩,⟨146,147,417,0⟩,⟨147,148,409,0⟩,⟨148,149,405,0⟩,⟨149,150,397,0⟩] :=
  join b011_139_144 b011_144_150

theorem b011_150_151 : Done 3 34 [⟨150,151,393,0⟩] :=
  one (R := 393) r011_888

theorem b011_151_152 : Done 3 34 [⟨151,152,385,0⟩] :=
  one (R := 385) r011_889

theorem b011_152_153 : Done 3 34 [⟨152,153,381,0⟩] :=
  one (R := 381) r011_890

theorem b011_151_153 : Done 3 34 [⟨151,152,385,0⟩,⟨152,153,381,0⟩] :=
  join b011_151_152 b011_152_153

theorem b011_150_153 : Done 3 34 [⟨150,151,393,0⟩,⟨151,152,385,0⟩,⟨152,153,381,0⟩] :=
  join b011_150_151 b011_151_153

theorem b011_153_154 : Done 3 34 [⟨153,154,374,0⟩] :=
  one (R := 374) r011_891

theorem b011_154_155 : Done 3 34 [⟨154,155,370,0⟩] :=
  one (R := 370) r011_892

theorem b011_155_156 : Done 3 34 [⟨155,156,363,0⟩] :=
  one (R := 363) r011_893

theorem b011_154_156 : Done 3 34 [⟨154,155,370,0⟩,⟨155,156,363,0⟩] :=
  join b011_154_155 b011_155_156

theorem b011_153_156 : Done 3 34 [⟨153,154,374,0⟩,⟨154,155,370,0⟩,⟨155,156,363,0⟩] :=
  join b011_153_154 b011_154_156

theorem b011_150_156 : Done 3 34 [⟨150,151,393,0⟩,⟨151,152,385,0⟩,⟨152,153,381,0⟩,⟨153,154,374,0⟩,⟨154,155,370,0⟩,⟨155,156,363,0⟩] :=
  join b011_150_153 b011_153_156

theorem b011_156_157 : Done 3 34 [⟨156,157,360,0⟩] :=
  one (R := 360) r011_894

theorem b011_157_158 : Done 3 34 [⟨157,158,353,0⟩] :=
  one (R := 353) r011_895

theorem b011_158_159 : Done 3 34 [⟨158,159,349,0⟩] :=
  one (R := 349) r011_896

theorem b011_157_159 : Done 3 34 [⟨157,158,353,0⟩,⟨158,159,349,0⟩] :=
  join b011_157_158 b011_158_159

theorem b011_156_159 : Done 3 34 [⟨156,157,360,0⟩,⟨157,158,353,0⟩,⟨158,159,349,0⟩] :=
  join b011_156_157 b011_157_159

theorem b011_159_160 : Done 3 34 [⟨159,160,343,0⟩] :=
  one (R := 343) r011_897

theorem b011_160_161 : Done 3 34 [⟨160,161,340,0⟩] :=
  one (R := 340) r011_898

theorem b011_161_162 : Done 3 34 [⟨161,162,333,0⟩] :=
  one (R := 333) r011_899

theorem b011_160_162 : Done 3 34 [⟨160,161,340,0⟩,⟨161,162,333,0⟩] :=
  join b011_160_161 b011_161_162

theorem b011_159_162 : Done 3 34 [⟨159,160,343,0⟩,⟨160,161,340,0⟩,⟨161,162,333,0⟩] :=
  join b011_159_160 b011_160_162

theorem b011_156_162 : Done 3 34 [⟨156,157,360,0⟩,⟨157,158,353,0⟩,⟨158,159,349,0⟩,⟨159,160,343,0⟩,⟨160,161,340,0⟩,⟨161,162,333,0⟩] :=
  join b011_156_159 b011_159_162

theorem b011_150_162 : Done 3 34 [⟨150,151,393,0⟩,⟨151,152,385,0⟩,⟨152,153,381,0⟩,⟨153,154,374,0⟩,⟨154,155,370,0⟩,⟨155,156,363,0⟩,⟨156,157,360,0⟩,⟨157,158,353,0⟩,⟨158,159,349,0⟩,⟨159,160,343,0⟩,⟨160,161,340,0⟩,⟨161,162,333,0⟩] :=
  join b011_150_156 b011_156_162

theorem b011_139_162 : Done 3 34 [⟨139,140,464,0⟩,⟨140,141,459,0⟩,⟨141,142,449,0⟩,⟨142,143,444,0⟩,⟨143,144,435,0⟩,⟨144,145,430,0⟩,⟨145,146,422,0⟩,⟨146,147,417,0⟩,⟨147,148,409,0⟩,⟨148,149,405,0⟩,⟨149,150,397,0⟩,⟨150,151,393,0⟩,⟨151,152,385,0⟩,⟨152,153,381,0⟩,⟨153,154,374,0⟩,⟨154,155,370,0⟩,⟨155,156,363,0⟩,⟨156,157,360,0⟩,⟨157,158,353,0⟩,⟨158,159,349,0⟩,⟨159,160,343,0⟩,⟨160,161,340,0⟩,⟨161,162,333,0⟩] :=
  join b011_139_150 b011_150_162

theorem b011_162_163 : Done 3 34 [⟨162,163,330,0⟩] :=
  one (R := 330) r011_900

theorem b011_163_164 : Done 3 34 [⟨163,164,324,0⟩] :=
  one (R := 324) r011_901

theorem b011_164_165 : Done 3 34 [⟨164,165,321,0⟩] :=
  one (R := 321) r011_902

theorem b011_163_165 : Done 3 34 [⟨163,164,324,0⟩,⟨164,165,321,0⟩] :=
  join b011_163_164 b011_164_165

theorem b011_162_165 : Done 3 34 [⟨162,163,330,0⟩,⟨163,164,324,0⟩,⟨164,165,321,0⟩] :=
  join b011_162_163 b011_163_165

theorem b011_165_166 : Done 3 34 [⟨165,166,316,0⟩] :=
  one (R := 316) r011_903

theorem b011_166_167 : Done 3 34 [⟨166,167,313,0⟩] :=
  one (R := 313) r011_904

theorem b011_167_168 : Done 3 34 [⟨167,168,307,0⟩] :=
  one (R := 307) r011_905

theorem b011_166_168 : Done 3 34 [⟨166,167,313,0⟩,⟨167,168,307,0⟩] :=
  join b011_166_167 b011_167_168

theorem b011_165_168 : Done 3 34 [⟨165,166,316,0⟩,⟨166,167,313,0⟩,⟨167,168,307,0⟩] :=
  join b011_165_166 b011_166_168

theorem b011_162_168 : Done 3 34 [⟨162,163,330,0⟩,⟨163,164,324,0⟩,⟨164,165,321,0⟩,⟨165,166,316,0⟩,⟨166,167,313,0⟩,⟨167,168,307,0⟩] :=
  join b011_162_165 b011_165_168

theorem b011_168_169 : Done 3 34 [⟨168,169,304,0⟩] :=
  one (R := 304) r011_906

theorem b011_169_170 : Done 3 34 [⟨169,170,299,0⟩] :=
  one (R := 299) r011_907

theorem b011_170_171 : Done 3 34 [⟨170,171,296,0⟩] :=
  one (R := 296) r011_908

theorem b011_169_171 : Done 3 34 [⟨169,170,299,0⟩,⟨170,171,296,0⟩] :=
  join b011_169_170 b011_170_171

theorem b011_168_171 : Done 3 34 [⟨168,169,304,0⟩,⟨169,170,299,0⟩,⟨170,171,296,0⟩] :=
  join b011_168_169 b011_169_171

theorem b011_171_172 : Done 3 34 [⟨171,172,291,0⟩] :=
  one (R := 291) r011_909

theorem b011_172_173 : Done 3 34 [⟨172,173,289,0⟩] :=
  one (R := 289) r011_910

theorem b011_173_174 : Done 3 34 [⟨173,174,284,0⟩] :=
  one (R := 284) r011_911

theorem b011_172_174 : Done 3 34 [⟨172,173,289,0⟩,⟨173,174,284,0⟩] :=
  join b011_172_173 b011_173_174

theorem b011_171_174 : Done 3 34 [⟨171,172,291,0⟩,⟨172,173,289,0⟩,⟨173,174,284,0⟩] :=
  join b011_171_172 b011_172_174

theorem b011_168_174 : Done 3 34 [⟨168,169,304,0⟩,⟨169,170,299,0⟩,⟨170,171,296,0⟩,⟨171,172,291,0⟩,⟨172,173,289,0⟩,⟨173,174,284,0⟩] :=
  join b011_168_171 b011_171_174

theorem b011_162_174 : Done 3 34 [⟨162,163,330,0⟩,⟨163,164,324,0⟩,⟨164,165,321,0⟩,⟨165,166,316,0⟩,⟨166,167,313,0⟩,⟨167,168,307,0⟩,⟨168,169,304,0⟩,⟨169,170,299,0⟩,⟨170,171,296,0⟩,⟨171,172,291,0⟩,⟨172,173,289,0⟩,⟨173,174,284,0⟩] :=
  join b011_162_168 b011_168_174

theorem b011_174_175 : Done 3 34 [⟨174,175,281,0⟩] :=
  one (R := 281) r011_912

theorem b011_175_176 : Done 3 34 [⟨175,176,277,0⟩] :=
  one (R := 277) r011_913

theorem b011_176_177 : Done 3 34 [⟨176,177,274,0⟩] :=
  one (R := 274) r011_914

theorem b011_175_177 : Done 3 34 [⟨175,176,277,0⟩,⟨176,177,274,0⟩] :=
  join b011_175_176 b011_176_177

theorem b011_174_177 : Done 3 34 [⟨174,175,281,0⟩,⟨175,176,277,0⟩,⟨176,177,274,0⟩] :=
  join b011_174_175 b011_175_177

theorem b011_177_178 : Done 3 34 [⟨177,178,270,0⟩] :=
  one (R := 270) r011_915

theorem b011_178_179 : Done 3 34 [⟨178,179,267,0⟩] :=
  one (R := 267) r011_916

theorem b011_179_180 : Done 3 34 [⟨179,180,263,0⟩] :=
  one (R := 263) r011_917

theorem b011_178_180 : Done 3 34 [⟨178,179,267,0⟩,⟨179,180,263,0⟩] :=
  join b011_178_179 b011_179_180

theorem b011_177_180 : Done 3 34 [⟨177,178,270,0⟩,⟨178,179,267,0⟩,⟨179,180,263,0⟩] :=
  join b011_177_178 b011_178_180

theorem b011_174_180 : Done 3 34 [⟨174,175,281,0⟩,⟨175,176,277,0⟩,⟨176,177,274,0⟩,⟨177,178,270,0⟩,⟨178,179,267,0⟩,⟨179,180,263,0⟩] :=
  join b011_174_177 b011_177_180

theorem b011_180_181 : Done 3 34 [⟨180,181,261,0⟩] :=
  one (R := 261) r011_918

theorem b011_181_182 : Done 3 34 [⟨181,182,256,0⟩] :=
  one (R := 256) r011_919

theorem b011_182_183 : Done 3 34 [⟨182,183,254,0⟩] :=
  one (R := 254) r011_920

theorem b011_181_183 : Done 3 34 [⟨181,182,256,0⟩,⟨182,183,254,0⟩] :=
  join b011_181_182 b011_182_183

theorem b011_180_183 : Done 3 34 [⟨180,181,261,0⟩,⟨181,182,256,0⟩,⟨182,183,254,0⟩] :=
  join b011_180_181 b011_181_183

theorem b011_183_184 : Done 3 34 [⟨183,184,250,0⟩] :=
  one (R := 250) r011_921

theorem b011_184_185 : Done 3 34 [⟨184,185,248,0⟩] :=
  one (R := 248) r011_922

theorem b011_185_186 : Done 3 34 [⟨185,186,244,0⟩] :=
  one (R := 244) r011_923

theorem b011_184_186 : Done 3 34 [⟨184,185,248,0⟩,⟨185,186,244,0⟩] :=
  join b011_184_185 b011_185_186

theorem b011_183_186 : Done 3 34 [⟨183,184,250,0⟩,⟨184,185,248,0⟩,⟨185,186,244,0⟩] :=
  join b011_183_184 b011_184_186

theorem b011_180_186 : Done 3 34 [⟨180,181,261,0⟩,⟨181,182,256,0⟩,⟨182,183,254,0⟩,⟨183,184,250,0⟩,⟨184,185,248,0⟩,⟨185,186,244,0⟩] :=
  join b011_180_183 b011_183_186

theorem b011_174_186 : Done 3 34 [⟨174,175,281,0⟩,⟨175,176,277,0⟩,⟨176,177,274,0⟩,⟨177,178,270,0⟩,⟨178,179,267,0⟩,⟨179,180,263,0⟩,⟨180,181,261,0⟩,⟨181,182,256,0⟩,⟨182,183,254,0⟩,⟨183,184,250,0⟩,⟨184,185,248,0⟩,⟨185,186,244,0⟩] :=
  join b011_174_180 b011_180_186

theorem b011_162_186 : Done 3 34 [⟨162,163,330,0⟩,⟨163,164,324,0⟩,⟨164,165,321,0⟩,⟨165,166,316,0⟩,⟨166,167,313,0⟩,⟨167,168,307,0⟩,⟨168,169,304,0⟩,⟨169,170,299,0⟩,⟨170,171,296,0⟩,⟨171,172,291,0⟩,⟨172,173,289,0⟩,⟨173,174,284,0⟩,⟨174,175,281,0⟩,⟨175,176,277,0⟩,⟨176,177,274,0⟩,⟨177,178,270,0⟩,⟨178,179,267,0⟩,⟨179,180,263,0⟩,⟨180,181,261,0⟩,⟨181,182,256,0⟩,⟨182,183,254,0⟩,⟨183,184,250,0⟩,⟨184,185,248,0⟩,⟨185,186,244,0⟩] :=
  join b011_162_174 b011_174_186

theorem b011_139_186 : Done 3 34 [⟨139,140,464,0⟩,⟨140,141,459,0⟩,⟨141,142,449,0⟩,⟨142,143,444,0⟩,⟨143,144,435,0⟩,⟨144,145,430,0⟩,⟨145,146,422,0⟩,⟨146,147,417,0⟩,⟨147,148,409,0⟩,⟨148,149,405,0⟩,⟨149,150,397,0⟩,⟨150,151,393,0⟩,⟨151,152,385,0⟩,⟨152,153,381,0⟩,⟨153,154,374,0⟩,⟨154,155,370,0⟩,⟨155,156,363,0⟩,⟨156,157,360,0⟩,⟨157,158,353,0⟩,⟨158,159,349,0⟩,⟨159,160,343,0⟩,⟨160,161,340,0⟩,⟨161,162,333,0⟩,⟨162,163,330,0⟩,⟨163,164,324,0⟩,⟨164,165,321,0⟩,⟨165,166,316,0⟩,⟨166,167,313,0⟩,⟨167,168,307,0⟩,⟨168,169,304,0⟩,⟨169,170,299,0⟩,⟨170,171,296,0⟩,⟨171,172,291,0⟩,⟨172,173,289,0⟩,⟨173,174,284,0⟩,⟨174,175,281,0⟩,⟨175,176,277,0⟩,⟨176,177,274,0⟩,⟨177,178,270,0⟩,⟨178,179,267,0⟩,⟨179,180,263,0⟩,⟨180,181,261,0⟩,⟨181,182,256,0⟩,⟨182,183,254,0⟩,⟨183,184,250,0⟩,⟨184,185,248,0⟩,⟨185,186,244,0⟩] :=
  join b011_139_162 b011_162_186

theorem b011_93_186 : Done 3 34 [⟨93,94,1140,0⟩,⟨94,95,1122,0⟩,⟨95,96,1087,0⟩,⟨96,97,1070,0⟩,⟨97,98,1037,0⟩,⟨98,99,1022,0⟩,⟨99,100,991,0⟩,⟨100,101,976,0⟩,⟨101,102,948,0⟩,⟨102,103,934,0⟩,⟨103,104,907,0⟩,⟨104,105,894,0⟩,⟨105,106,869,0⟩,⟨106,107,857,0⟩,⟨107,108,833,0⟩,⟨108,109,821,0⟩,⟨109,110,799,0⟩,⟨110,111,788,0⟩,⟨111,112,767,0⟩,⟨112,113,757,0⟩,⟨113,114,737,0⟩,⟨114,115,728,0⟩,⟨115,116,709,0⟩,⟨116,117,700,0⟩,⟨117,118,682,0⟩,⟨118,119,673,0⟩,⟨119,120,657,0⟩,⟨120,121,648,0⟩,⟨121,122,633,0⟩,⟨122,123,625,0⟩,⟨123,124,610,0⟩,⟨124,125,602,0⟩,⟨125,126,588,0⟩,⟨126,127,581,0⟩,⟨127,128,568,0⟩,⟨128,129,561,0⟩,⟨129,130,548,0⟩,⟨130,131,542,0⟩,⟨131,132,529,0⟩,⟨132,133,523,0⟩,⟨133,134,512,0⟩,⟨134,135,506,0⟩,⟨135,136,495,0⟩,⟨136,137,489,0⟩,⟨137,138,479,0⟩,⟨138,139,474,0⟩,⟨139,140,464,0⟩,⟨140,141,459,0⟩,⟨141,142,449,0⟩,⟨142,143,444,0⟩,⟨143,144,435,0⟩,⟨144,145,430,0⟩,⟨145,146,422,0⟩,⟨146,147,417,0⟩,⟨147,148,409,0⟩,⟨148,149,405,0⟩,⟨149,150,397,0⟩,⟨150,151,393,0⟩,⟨151,152,385,0⟩,⟨152,153,381,0⟩,⟨153,154,374,0⟩,⟨154,155,370,0⟩,⟨155,156,363,0⟩,⟨156,157,360,0⟩,⟨157,158,353,0⟩,⟨158,159,349,0⟩,⟨159,160,343,0⟩,⟨160,161,340,0⟩,⟨161,162,333,0⟩,⟨162,163,330,0⟩,⟨163,164,324,0⟩,⟨164,165,321,0⟩,⟨165,166,316,0⟩,⟨166,167,313,0⟩,⟨167,168,307,0⟩,⟨168,169,304,0⟩,⟨169,170,299,0⟩,⟨170,171,296,0⟩,⟨171,172,291,0⟩,⟨172,173,289,0⟩,⟨173,174,284,0⟩,⟨174,175,281,0⟩,⟨175,176,277,0⟩,⟨176,177,274,0⟩,⟨177,178,270,0⟩,⟨178,179,267,0⟩,⟨179,180,263,0⟩,⟨180,181,261,0⟩,⟨181,182,256,0⟩,⟨182,183,254,0⟩,⟨183,184,250,0⟩,⟨184,185,248,0⟩,⟨185,186,244,0⟩] :=
  join b011_93_139 b011_139_186

theorem b011_0_186 : Done 3 34 [⟨0,1,368609688,741455⟩,⟨1,2,9860166,331588⟩,⟨2,3,4624834,280243⟩,⟨3,4,1672758,223557⟩,⟨4,5,1148667,205642⟩,⟨5,6,628140,179829⟩,⟨6,7,489070,170101⟩,⟨7,8,318184,154603⟩,⟨8,9,263755,148290⟩,⟨9,10,188873,137684⟩,⟨10,11,162555,133168⟩,⟨11,12,123712,125328⟩,⟨12,13,109172,121894⟩,⟨13,14,86656,0⟩,⟨14,15,77850,0⟩,⟨15,16,63730,0⟩,⟨16,17,58026,0⟩,⟨17,18,48634,0⟩,⟨18,19,44745,0⟩,⟨19,20,38207,0⟩,⟨20,21,35446,0⟩,⟨21,22,30726,0⟩,⟨22,23,28701,0⟩,⟨23,24,25190,0⟩,⟨24,25,23664,0⟩,⟨25,26,20987,0⟩,⟨26,27,19810,0⟩,⟨27,28,17727,0⟩,⟨28,29,16802,0⟩,⟨29,30,15150,0⟩,⟨30,31,14411,0⟩,⟨31,32,13082,0⟩,⟨32,33,12483,0⟩,⟨33,34,11398,0⟩,⟨34,35,10906,0⟩,⟨35,36,10010,0⟩,⟨36,37,9601,0⟩,⟨37,38,8854,0⟩,⟨38,39,8511,0⟩,⟨39,40,7881,0⟩,⟨40,41,7591,0⟩,⟨41,42,7055,0⟩,⟨42,43,6807,0⟩,⟨43,44,6349,0⟩,⟨44,45,6136,0⟩,⟨45,46,5740,0⟩,⟨46,47,5556,0⟩,⟨47,48,5212,0⟩,⟨48,49,5052,0⟩,⟨49,50,4752,0⟩,⟨50,51,4611,0⟩,⟨51,52,4348,0⟩,⟨52,53,4224,0⟩,⟨53,54,3992,0⟩,⟨54,55,3882,0⟩,⟨55,56,3676,0⟩,⟨56,57,3579,0⟩,⟨57,58,3395,0⟩,⟨58,59,3309,0⟩,⟨59,60,3145,0⟩,⟨60,61,3067,0⟩,⟨61,62,2920,0⟩,⟨62,63,2850,0⟩,⟨63,64,2717,0⟩,⟨64,65,2654,0⟩,⟨65,66,2535,0⟩,⟨66,67,2478,0⟩,⟨67,68,2369,0⟩,⟨68,69,2318,0⟩,⟨69,70,2219,0⟩,⟨70,71,2172,0⟩,⟨71,72,2082,0⟩,⟨72,73,2039,0⟩,⟨73,74,1957,0⟩,⟨74,75,1918,0⟩,⟨75,76,1842,0⟩,⟨76,77,1806,0⟩,⟨77,78,1737,0⟩,⟨78,79,1704,0⟩,⟨79,80,1641,0⟩,⟨80,81,1610,0⟩,⟨81,82,1552,0⟩,⟨82,83,1524,0⟩,⟨83,84,1469,0⟩,⟨84,85,1443,0⟩,⟨85,86,1393,0⟩,⟨86,87,1369,0⟩,⟨87,88,1323,0⟩,⟨88,89,1300,0⟩,⟨89,90,1257,0⟩,⟨90,91,1237,0⟩,⟨91,92,1196,0⟩,⟨92,93,1177,0⟩,⟨93,94,1140,0⟩,⟨94,95,1122,0⟩,⟨95,96,1087,0⟩,⟨96,97,1070,0⟩,⟨97,98,1037,0⟩,⟨98,99,1022,0⟩,⟨99,100,991,0⟩,⟨100,101,976,0⟩,⟨101,102,948,0⟩,⟨102,103,934,0⟩,⟨103,104,907,0⟩,⟨104,105,894,0⟩,⟨105,106,869,0⟩,⟨106,107,857,0⟩,⟨107,108,833,0⟩,⟨108,109,821,0⟩,⟨109,110,799,0⟩,⟨110,111,788,0⟩,⟨111,112,767,0⟩,⟨112,113,757,0⟩,⟨113,114,737,0⟩,⟨114,115,728,0⟩,⟨115,116,709,0⟩,⟨116,117,700,0⟩,⟨117,118,682,0⟩,⟨118,119,673,0⟩,⟨119,120,657,0⟩,⟨120,121,648,0⟩,⟨121,122,633,0⟩,⟨122,123,625,0⟩,⟨123,124,610,0⟩,⟨124,125,602,0⟩,⟨125,126,588,0⟩,⟨126,127,581,0⟩,⟨127,128,568,0⟩,⟨128,129,561,0⟩,⟨129,130,548,0⟩,⟨130,131,542,0⟩,⟨131,132,529,0⟩,⟨132,133,523,0⟩,⟨133,134,512,0⟩,⟨134,135,506,0⟩,⟨135,136,495,0⟩,⟨136,137,489,0⟩,⟨137,138,479,0⟩,⟨138,139,474,0⟩,⟨139,140,464,0⟩,⟨140,141,459,0⟩,⟨141,142,449,0⟩,⟨142,143,444,0⟩,⟨143,144,435,0⟩,⟨144,145,430,0⟩,⟨145,146,422,0⟩,⟨146,147,417,0⟩,⟨147,148,409,0⟩,⟨148,149,405,0⟩,⟨149,150,397,0⟩,⟨150,151,393,0⟩,⟨151,152,385,0⟩,⟨152,153,381,0⟩,⟨153,154,374,0⟩,⟨154,155,370,0⟩,⟨155,156,363,0⟩,⟨156,157,360,0⟩,⟨157,158,353,0⟩,⟨158,159,349,0⟩,⟨159,160,343,0⟩,⟨160,161,340,0⟩,⟨161,162,333,0⟩,⟨162,163,330,0⟩,⟨163,164,324,0⟩,⟨164,165,321,0⟩,⟨165,166,316,0⟩,⟨166,167,313,0⟩,⟨167,168,307,0⟩,⟨168,169,304,0⟩,⟨169,170,299,0⟩,⟨170,171,296,0⟩,⟨171,172,291,0⟩,⟨172,173,289,0⟩,⟨173,174,284,0⟩,⟨174,175,281,0⟩,⟨175,176,277,0⟩,⟨176,177,274,0⟩,⟨177,178,270,0⟩,⟨178,179,267,0⟩,⟨179,180,263,0⟩,⟨180,181,261,0⟩,⟨181,182,256,0⟩,⟨182,183,254,0⟩,⟨183,184,250,0⟩,⟨184,185,248,0⟩,⟨185,186,244,0⟩] :=
  join b011_0_93 b011_93_186

theorem b011_186_187 : Done 3 34 [⟨186,187,242,0⟩] :=
  one (R := 242) r011_924

theorem b011_187_188 : Done 3 34 [⟨187,188,238,0⟩] :=
  one (R := 238) r011_925

theorem b011_186_188 : Done 3 34 [⟨186,187,242,0⟩,⟨187,188,238,0⟩] :=
  join b011_186_187 b011_187_188

theorem b011_188_189 : Done 3 34 [⟨188,189,236,0⟩] :=
  one (R := 236) r011_926

theorem b011_189_190 : Done 3 34 [⟨189,190,233,0⟩] :=
  one (R := 233) r011_927

theorem b011_190_191 : Done 3 34 [⟨190,191,231,0⟩] :=
  one (R := 231) r011_928

theorem b011_189_191 : Done 3 34 [⟨189,190,233,0⟩,⟨190,191,231,0⟩] :=
  join b011_189_190 b011_190_191

theorem b011_188_191 : Done 3 34 [⟨188,189,236,0⟩,⟨189,190,233,0⟩,⟨190,191,231,0⟩] :=
  join b011_188_189 b011_189_191

theorem b011_186_191 : Done 3 34 [⟨186,187,242,0⟩,⟨187,188,238,0⟩,⟨188,189,236,0⟩,⟨189,190,233,0⟩,⟨190,191,231,0⟩] :=
  join b011_186_188 b011_188_191

theorem b011_191_192 : Done 3 34 [⟨191,192,227,0⟩] :=
  one (R := 227) r011_929

theorem b011_192_193 : Done 3 34 [⟨192,193,225,0⟩] :=
  one (R := 225) r011_930

theorem b011_193_194 : Done 3 34 [⟨193,194,222,0⟩] :=
  one (R := 222) r011_931

theorem b011_192_194 : Done 3 34 [⟨192,193,225,0⟩,⟨193,194,222,0⟩] :=
  join b011_192_193 b011_193_194

theorem b011_191_194 : Done 3 34 [⟨191,192,227,0⟩,⟨192,193,225,0⟩,⟨193,194,222,0⟩] :=
  join b011_191_192 b011_192_194

theorem b011_194_195 : Done 3 34 [⟨194,195,220,0⟩] :=
  one (R := 220) r011_932

theorem b011_195_196 : Done 3 34 [⟨195,196,217,0⟩] :=
  one (R := 217) r011_933

theorem b011_196_197 : Done 3 34 [⟨196,197,215,0⟩] :=
  one (R := 215) r011_934

theorem b011_195_197 : Done 3 34 [⟨195,196,217,0⟩,⟨196,197,215,0⟩] :=
  join b011_195_196 b011_196_197

theorem b011_194_197 : Done 3 34 [⟨194,195,220,0⟩,⟨195,196,217,0⟩,⟨196,197,215,0⟩] :=
  join b011_194_195 b011_195_197

theorem b011_191_197 : Done 3 34 [⟨191,192,227,0⟩,⟨192,193,225,0⟩,⟨193,194,222,0⟩,⟨194,195,220,0⟩,⟨195,196,217,0⟩,⟨196,197,215,0⟩] :=
  join b011_191_194 b011_194_197

theorem b011_186_197 : Done 3 34 [⟨186,187,242,0⟩,⟨187,188,238,0⟩,⟨188,189,236,0⟩,⟨189,190,233,0⟩,⟨190,191,231,0⟩,⟨191,192,227,0⟩,⟨192,193,225,0⟩,⟨193,194,222,0⟩,⟨194,195,220,0⟩,⟨195,196,217,0⟩,⟨196,197,215,0⟩] :=
  join b011_186_191 b011_191_197

theorem b011_197_198 : Done 3 34 [⟨197,198,212,0⟩] :=
  one (R := 212) r011_935

theorem b011_198_199 : Done 3 34 [⟨198,199,210,0⟩] :=
  one (R := 210) r011_936

theorem b011_199_200 : Done 3 34 [⟨199,200,207,0⟩] :=
  one (R := 207) r011_937

theorem b011_198_200 : Done 3 34 [⟨198,199,210,0⟩,⟨199,200,207,0⟩] :=
  join b011_198_199 b011_199_200

theorem b011_197_200 : Done 3 34 [⟨197,198,212,0⟩,⟨198,199,210,0⟩,⟨199,200,207,0⟩] :=
  join b011_197_198 b011_198_200

theorem b011_200_201 : Done 3 34 [⟨200,201,206,0⟩] :=
  one (R := 206) r011_938

theorem b011_201_202 : Done 3 34 [⟨201,202,203,0⟩] :=
  one (R := 203) r011_939

theorem b011_202_203 : Done 3 34 [⟨202,203,201,0⟩] :=
  one (R := 201) r011_940

theorem b011_201_203 : Done 3 34 [⟨201,202,203,0⟩,⟨202,203,201,0⟩] :=
  join b011_201_202 b011_202_203

theorem b011_200_203 : Done 3 34 [⟨200,201,206,0⟩,⟨201,202,203,0⟩,⟨202,203,201,0⟩] :=
  join b011_200_201 b011_201_203

theorem b011_197_203 : Done 3 34 [⟨197,198,212,0⟩,⟨198,199,210,0⟩,⟨199,200,207,0⟩,⟨200,201,206,0⟩,⟨201,202,203,0⟩,⟨202,203,201,0⟩] :=
  join b011_197_200 b011_200_203

theorem b011_203_204 : Done 3 34 [⟨203,204,198,0⟩] :=
  one (R := 198) r011_941

theorem b011_204_205 : Done 3 34 [⟨204,205,197,0⟩] :=
  one (R := 197) r011_942

theorem b011_205_206 : Done 3 34 [⟨205,206,194,0⟩] :=
  one (R := 194) r011_943

theorem b011_204_206 : Done 3 34 [⟨204,205,197,0⟩,⟨205,206,194,0⟩] :=
  join b011_204_205 b011_205_206

theorem b011_203_206 : Done 3 34 [⟨203,204,198,0⟩,⟨204,205,197,0⟩,⟨205,206,194,0⟩] :=
  join b011_203_204 b011_204_206

theorem b011_206_207 : Done 3 34 [⟨206,207,192,0⟩] :=
  one (R := 192) r011_944

theorem b011_207_208 : Done 3 34 [⟨207,208,190,0⟩] :=
  one (R := 190) r011_945

theorem b011_208_209 : Done 3 34 [⟨208,209,188,0⟩] :=
  one (R := 188) r011_946

theorem b011_207_209 : Done 3 34 [⟨207,208,190,0⟩,⟨208,209,188,0⟩] :=
  join b011_207_208 b011_208_209

theorem b011_206_209 : Done 3 34 [⟨206,207,192,0⟩,⟨207,208,190,0⟩,⟨208,209,188,0⟩] :=
  join b011_206_207 b011_207_209

theorem b011_203_209 : Done 3 34 [⟨203,204,198,0⟩,⟨204,205,197,0⟩,⟨205,206,194,0⟩,⟨206,207,192,0⟩,⟨207,208,190,0⟩,⟨208,209,188,0⟩] :=
  join b011_203_206 b011_206_209

theorem b011_197_209 : Done 3 34 [⟨197,198,212,0⟩,⟨198,199,210,0⟩,⟨199,200,207,0⟩,⟨200,201,206,0⟩,⟨201,202,203,0⟩,⟨202,203,201,0⟩,⟨203,204,198,0⟩,⟨204,205,197,0⟩,⟨205,206,194,0⟩,⟨206,207,192,0⟩,⟨207,208,190,0⟩,⟨208,209,188,0⟩] :=
  join b011_197_203 b011_203_209

theorem b011_186_209 : Done 3 34 [⟨186,187,242,0⟩,⟨187,188,238,0⟩,⟨188,189,236,0⟩,⟨189,190,233,0⟩,⟨190,191,231,0⟩,⟨191,192,227,0⟩,⟨192,193,225,0⟩,⟨193,194,222,0⟩,⟨194,195,220,0⟩,⟨195,196,217,0⟩,⟨196,197,215,0⟩,⟨197,198,212,0⟩,⟨198,199,210,0⟩,⟨199,200,207,0⟩,⟨200,201,206,0⟩,⟨201,202,203,0⟩,⟨202,203,201,0⟩,⟨203,204,198,0⟩,⟨204,205,197,0⟩,⟨205,206,194,0⟩,⟨206,207,192,0⟩,⟨207,208,190,0⟩,⟨208,209,188,0⟩] :=
  join b011_186_197 b011_197_209

theorem b011_209_210 : Done 3 34 [⟨209,210,186,0⟩] :=
  one (R := 186) r011_947

theorem b011_210_211 : Done 3 34 [⟨210,211,184,0⟩] :=
  one (R := 184) r011_948

theorem b011_209_211 : Done 3 34 [⟨209,210,186,0⟩,⟨210,211,184,0⟩] :=
  join b011_209_210 b011_210_211

theorem b011_211_212 : Done 3 34 [⟨211,212,182,0⟩] :=
  one (R := 182) r011_949

theorem b011_212_213 : Done 3 34 [⟨212,213,180,0⟩] :=
  one (R := 180) r011_950

theorem b011_213_214 : Done 3 34 [⟨213,214,178,0⟩] :=
  one (R := 178) r011_951

theorem b011_212_214 : Done 3 34 [⟨212,213,180,0⟩,⟨213,214,178,0⟩] :=
  join b011_212_213 b011_213_214

theorem b011_211_214 : Done 3 34 [⟨211,212,182,0⟩,⟨212,213,180,0⟩,⟨213,214,178,0⟩] :=
  join b011_211_212 b011_212_214

theorem b011_209_214 : Done 3 34 [⟨209,210,186,0⟩,⟨210,211,184,0⟩,⟨211,212,182,0⟩,⟨212,213,180,0⟩,⟨213,214,178,0⟩] :=
  join b011_209_211 b011_211_214

theorem b011_214_215 : Done 3 34 [⟨214,215,177,0⟩] :=
  one (R := 177) r011_952

theorem b011_215_216 : Done 3 34 [⟨215,216,174,0⟩] :=
  one (R := 174) r011_953

theorem b011_216_217 : Done 3 34 [⟨216,217,173,0⟩] :=
  one (R := 173) r011_954

theorem b011_215_217 : Done 3 34 [⟨215,216,174,0⟩,⟨216,217,173,0⟩] :=
  join b011_215_216 b011_216_217

theorem b011_214_217 : Done 3 34 [⟨214,215,177,0⟩,⟨215,216,174,0⟩,⟨216,217,173,0⟩] :=
  join b011_214_215 b011_215_217

theorem b011_217_218 : Done 3 34 [⟨217,218,171,0⟩] :=
  one (R := 171) r011_955

theorem b011_218_219 : Done 3 34 [⟨218,219,169,0⟩] :=
  one (R := 169) r011_956

theorem b011_219_220 : Done 3 34 [⟨219,220,167,0⟩] :=
  one (R := 167) r011_957

theorem b011_218_220 : Done 3 34 [⟨218,219,169,0⟩,⟨219,220,167,0⟩] :=
  join b011_218_219 b011_219_220

theorem b011_217_220 : Done 3 34 [⟨217,218,171,0⟩,⟨218,219,169,0⟩,⟨219,220,167,0⟩] :=
  join b011_217_218 b011_218_220

theorem b011_214_220 : Done 3 34 [⟨214,215,177,0⟩,⟨215,216,174,0⟩,⟨216,217,173,0⟩,⟨217,218,171,0⟩,⟨218,219,169,0⟩,⟨219,220,167,0⟩] :=
  join b011_214_217 b011_217_220

theorem b011_209_220 : Done 3 34 [⟨209,210,186,0⟩,⟨210,211,184,0⟩,⟨211,212,182,0⟩,⟨212,213,180,0⟩,⟨213,214,178,0⟩,⟨214,215,177,0⟩,⟨215,216,174,0⟩,⟨216,217,173,0⟩,⟨217,218,171,0⟩,⟨218,219,169,0⟩,⟨219,220,167,0⟩] :=
  join b011_209_214 b011_214_220

theorem b011_220_221 : Done 3 34 [⟨220,221,166,0⟩] :=
  one (R := 166) r011_958

theorem b011_221_222 : Done 3 34 [⟨221,222,164,0⟩] :=
  one (R := 164) r011_959

theorem b011_222_223 : Done 3 34 [⟨222,223,163,0⟩] :=
  one (R := 163) r011_960

theorem b011_221_223 : Done 3 34 [⟨221,222,164,0⟩,⟨222,223,163,0⟩] :=
  join b011_221_222 b011_222_223

theorem b011_220_223 : Done 3 34 [⟨220,221,166,0⟩,⟨221,222,164,0⟩,⟨222,223,163,0⟩] :=
  join b011_220_221 b011_221_223

theorem b011_223_224 : Done 3 34 [⟨223,224,160,0⟩] :=
  one (R := 160) r011_961

theorem b011_224_225 : Done 3 34 [⟨224,225,159,0⟩] :=
  one (R := 159) r011_962

theorem b011_225_226 : Done 3 34 [⟨225,226,157,0⟩] :=
  one (R := 157) r011_963

theorem b011_224_226 : Done 3 34 [⟨224,225,159,0⟩,⟨225,226,157,0⟩] :=
  join b011_224_225 b011_225_226

theorem b011_223_226 : Done 3 34 [⟨223,224,160,0⟩,⟨224,225,159,0⟩,⟨225,226,157,0⟩] :=
  join b011_223_224 b011_224_226

theorem b011_220_226 : Done 3 34 [⟨220,221,166,0⟩,⟨221,222,164,0⟩,⟨222,223,163,0⟩,⟨223,224,160,0⟩,⟨224,225,159,0⟩,⟨225,226,157,0⟩] :=
  join b011_220_223 b011_223_226

theorem b011_226_227 : Done 3 34 [⟨226,227,156,0⟩] :=
  one (R := 156) r011_964

theorem b011_227_228 : Done 3 34 [⟨227,228,154,0⟩] :=
  one (R := 154) r011_965

theorem b011_228_229 : Done 3 34 [⟨228,229,153,0⟩] :=
  one (R := 153) r011_966

theorem b011_227_229 : Done 3 34 [⟨227,228,154,0⟩,⟨228,229,153,0⟩] :=
  join b011_227_228 b011_228_229

theorem b011_226_229 : Done 3 34 [⟨226,227,156,0⟩,⟨227,228,154,0⟩,⟨228,229,153,0⟩] :=
  join b011_226_227 b011_227_229

theorem b011_229_230 : Done 3 34 [⟨229,230,151,0⟩] :=
  one (R := 151) r011_967

theorem b011_230_231 : Done 3 34 [⟨230,231,150,0⟩] :=
  one (R := 150) r011_968

theorem b011_231_232 : Done 3 34 [⟨231,232,148,0⟩] :=
  one (R := 148) r011_969

theorem b011_230_232 : Done 3 34 [⟨230,231,150,0⟩,⟨231,232,148,0⟩] :=
  join b011_230_231 b011_231_232

theorem b011_229_232 : Done 3 34 [⟨229,230,151,0⟩,⟨230,231,150,0⟩,⟨231,232,148,0⟩] :=
  join b011_229_230 b011_230_232

theorem b011_226_232 : Done 3 34 [⟨226,227,156,0⟩,⟨227,228,154,0⟩,⟨228,229,153,0⟩,⟨229,230,151,0⟩,⟨230,231,150,0⟩,⟨231,232,148,0⟩] :=
  join b011_226_229 b011_229_232

theorem b011_220_232 : Done 3 34 [⟨220,221,166,0⟩,⟨221,222,164,0⟩,⟨222,223,163,0⟩,⟨223,224,160,0⟩,⟨224,225,159,0⟩,⟨225,226,157,0⟩,⟨226,227,156,0⟩,⟨227,228,154,0⟩,⟨228,229,153,0⟩,⟨229,230,151,0⟩,⟨230,231,150,0⟩,⟨231,232,148,0⟩] :=
  join b011_220_226 b011_226_232

theorem b011_209_232 : Done 3 34 [⟨209,210,186,0⟩,⟨210,211,184,0⟩,⟨211,212,182,0⟩,⟨212,213,180,0⟩,⟨213,214,178,0⟩,⟨214,215,177,0⟩,⟨215,216,174,0⟩,⟨216,217,173,0⟩,⟨217,218,171,0⟩,⟨218,219,169,0⟩,⟨219,220,167,0⟩,⟨220,221,166,0⟩,⟨221,222,164,0⟩,⟨222,223,163,0⟩,⟨223,224,160,0⟩,⟨224,225,159,0⟩,⟨225,226,157,0⟩,⟨226,227,156,0⟩,⟨227,228,154,0⟩,⟨228,229,153,0⟩,⟨229,230,151,0⟩,⟨230,231,150,0⟩,⟨231,232,148,0⟩] :=
  join b011_209_220 b011_220_232

theorem b011_186_232 : Done 3 34 [⟨186,187,242,0⟩,⟨187,188,238,0⟩,⟨188,189,236,0⟩,⟨189,190,233,0⟩,⟨190,191,231,0⟩,⟨191,192,227,0⟩,⟨192,193,225,0⟩,⟨193,194,222,0⟩,⟨194,195,220,0⟩,⟨195,196,217,0⟩,⟨196,197,215,0⟩,⟨197,198,212,0⟩,⟨198,199,210,0⟩,⟨199,200,207,0⟩,⟨200,201,206,0⟩,⟨201,202,203,0⟩,⟨202,203,201,0⟩,⟨203,204,198,0⟩,⟨204,205,197,0⟩,⟨205,206,194,0⟩,⟨206,207,192,0⟩,⟨207,208,190,0⟩,⟨208,209,188,0⟩,⟨209,210,186,0⟩,⟨210,211,184,0⟩,⟨211,212,182,0⟩,⟨212,213,180,0⟩,⟨213,214,178,0⟩,⟨214,215,177,0⟩,⟨215,216,174,0⟩,⟨216,217,173,0⟩,⟨217,218,171,0⟩,⟨218,219,169,0⟩,⟨219,220,167,0⟩,⟨220,221,166,0⟩,⟨221,222,164,0⟩,⟨222,223,163,0⟩,⟨223,224,160,0⟩,⟨224,225,159,0⟩,⟨225,226,157,0⟩,⟨226,227,156,0⟩,⟨227,228,154,0⟩,⟨228,229,153,0⟩,⟨229,230,151,0⟩,⟨230,231,150,0⟩,⟨231,232,148,0⟩] :=
  join b011_186_209 b011_209_232

theorem b011_232_233 : Done 3 34 [⟨232,233,147,0⟩] :=
  one (R := 147) r011_970

theorem b011_233_234 : Done 3 34 [⟨233,234,145,0⟩] :=
  one (R := 145) r011_971

theorem b011_232_234 : Done 3 34 [⟨232,233,147,0⟩,⟨233,234,145,0⟩] :=
  join b011_232_233 b011_233_234

theorem b011_234_235 : Done 3 34 [⟨234,235,144,0⟩] :=
  one (R := 144) r011_972

theorem b011_235_236 : Done 3 34 [⟨235,236,143,0⟩] :=
  one (R := 143) r011_973

theorem b011_236_237 : Done 3 34 [⟨236,237,142,0⟩] :=
  one (R := 142) r011_974

theorem b011_235_237 : Done 3 34 [⟨235,236,143,0⟩,⟨236,237,142,0⟩] :=
  join b011_235_236 b011_236_237

theorem b011_234_237 : Done 3 34 [⟨234,235,144,0⟩,⟨235,236,143,0⟩,⟨236,237,142,0⟩] :=
  join b011_234_235 b011_235_237

theorem b011_232_237 : Done 3 34 [⟨232,233,147,0⟩,⟨233,234,145,0⟩,⟨234,235,144,0⟩,⟨235,236,143,0⟩,⟨236,237,142,0⟩] :=
  join b011_232_234 b011_234_237

theorem b011_237_238 : Done 3 34 [⟨237,238,140,0⟩] :=
  one (R := 140) r011_975

theorem b011_238_239 : Done 3 34 [⟨238,239,139,0⟩] :=
  one (R := 139) r011_976

theorem b011_239_240 : Done 3 34 [⟨239,240,137,0⟩] :=
  one (R := 137) r011_977

theorem b011_238_240 : Done 3 34 [⟨238,239,139,0⟩,⟨239,240,137,0⟩] :=
  join b011_238_239 b011_239_240

theorem b011_237_240 : Done 3 34 [⟨237,238,140,0⟩,⟨238,239,139,0⟩,⟨239,240,137,0⟩] :=
  join b011_237_238 b011_238_240

theorem b011_240_241 : Done 3 34 [⟨240,241,136,0⟩] :=
  one (R := 136) r011_978

theorem b011_241_242 : Done 3 34 [⟨241,242,135,0⟩] :=
  one (R := 135) r011_979

theorem b011_242_243 : Done 3 34 [⟨242,243,134,0⟩] :=
  one (R := 134) r011_980

theorem b011_241_243 : Done 3 34 [⟨241,242,135,0⟩,⟨242,243,134,0⟩] :=
  join b011_241_242 b011_242_243

theorem b011_240_243 : Done 3 34 [⟨240,241,136,0⟩,⟨241,242,135,0⟩,⟨242,243,134,0⟩] :=
  join b011_240_241 b011_241_243

theorem b011_237_243 : Done 3 34 [⟨237,238,140,0⟩,⟨238,239,139,0⟩,⟨239,240,137,0⟩,⟨240,241,136,0⟩,⟨241,242,135,0⟩,⟨242,243,134,0⟩] :=
  join b011_237_240 b011_240_243

theorem b011_232_243 : Done 3 34 [⟨232,233,147,0⟩,⟨233,234,145,0⟩,⟨234,235,144,0⟩,⟨235,236,143,0⟩,⟨236,237,142,0⟩,⟨237,238,140,0⟩,⟨238,239,139,0⟩,⟨239,240,137,0⟩,⟨240,241,136,0⟩,⟨241,242,135,0⟩,⟨242,243,134,0⟩] :=
  join b011_232_237 b011_237_243

theorem b011_243_244 : Done 3 34 [⟨243,244,132,0⟩] :=
  one (R := 132) r011_981

theorem b011_244_245 : Done 3 34 [⟨244,245,131,0⟩] :=
  one (R := 131) r011_982

theorem b011_245_246 : Done 3 34 [⟨245,246,130,0⟩] :=
  one (R := 130) r011_983

theorem b011_244_246 : Done 3 34 [⟨244,245,131,0⟩,⟨245,246,130,0⟩] :=
  join b011_244_245 b011_245_246

theorem b011_243_246 : Done 3 34 [⟨243,244,132,0⟩,⟨244,245,131,0⟩,⟨245,246,130,0⟩] :=
  join b011_243_244 b011_244_246

theorem b011_246_247 : Done 3 34 [⟨246,247,129,0⟩] :=
  one (R := 129) r011_984

theorem b011_247_248 : Done 3 34 [⟨247,249,127,0⟩] :=
  one (R := 127) r011_985

theorem b011_248_249 : Done 3 34 [⟨249,250,125,0⟩] :=
  one (R := 125) r011_986

theorem b011_247_249 : Done 3 34 [⟨247,249,127,0⟩,⟨249,250,125,0⟩] :=
  join b011_247_248 b011_248_249

theorem b011_246_249 : Done 3 34 [⟨246,247,129,0⟩,⟨247,249,127,0⟩,⟨249,250,125,0⟩] :=
  join b011_246_247 b011_247_249

theorem b011_243_249 : Done 3 34 [⟨243,244,132,0⟩,⟨244,245,131,0⟩,⟨245,246,130,0⟩,⟨246,247,129,0⟩,⟨247,249,127,0⟩,⟨249,250,125,0⟩] :=
  join b011_243_246 b011_246_249

theorem b011_249_250 : Done 3 34 [⟨250,251,124,0⟩] :=
  one (R := 124) r011_987

theorem b011_250_251 : Done 3 34 [⟨251,252,123,0⟩] :=
  one (R := 123) r011_988

theorem b011_251_252 : Done 3 34 [⟨252,253,122,0⟩] :=
  one (R := 122) r011_989

theorem b011_250_252 : Done 3 34 [⟨251,252,123,0⟩,⟨252,253,122,0⟩] :=
  join b011_250_251 b011_251_252

theorem b011_249_252 : Done 3 34 [⟨250,251,124,0⟩,⟨251,252,123,0⟩,⟨252,253,122,0⟩] :=
  join b011_249_250 b011_250_252

theorem b011_252_253 : Done 3 34 [⟨253,254,121,0⟩] :=
  one (R := 121) r011_990

theorem b011_253_254 : Done 3 34 [⟨254,255,120,0⟩] :=
  one (R := 120) r011_991

theorem b011_254_255 : Done 3 34 [⟨255,256,119,0⟩] :=
  one (R := 119) r011_992

theorem b011_253_255 : Done 3 34 [⟨254,255,120,0⟩,⟨255,256,119,0⟩] :=
  join b011_253_254 b011_254_255

theorem b011_252_255 : Done 3 34 [⟨253,254,121,0⟩,⟨254,255,120,0⟩,⟨255,256,119,0⟩] :=
  join b011_252_253 b011_253_255

theorem b011_249_255 : Done 3 34 [⟨250,251,124,0⟩,⟨251,252,123,0⟩,⟨252,253,122,0⟩,⟨253,254,121,0⟩,⟨254,255,120,0⟩,⟨255,256,119,0⟩] :=
  join b011_249_252 b011_252_255

theorem b011_243_255 : Done 3 34 [⟨243,244,132,0⟩,⟨244,245,131,0⟩,⟨245,246,130,0⟩,⟨246,247,129,0⟩,⟨247,249,127,0⟩,⟨249,250,125,0⟩,⟨250,251,124,0⟩,⟨251,252,123,0⟩,⟨252,253,122,0⟩,⟨253,254,121,0⟩,⟨254,255,120,0⟩,⟨255,256,119,0⟩] :=
  join b011_243_249 b011_249_255

theorem b011_232_255 : Done 3 34 [⟨232,233,147,0⟩,⟨233,234,145,0⟩,⟨234,235,144,0⟩,⟨235,236,143,0⟩,⟨236,237,142,0⟩,⟨237,238,140,0⟩,⟨238,239,139,0⟩,⟨239,240,137,0⟩,⟨240,241,136,0⟩,⟨241,242,135,0⟩,⟨242,243,134,0⟩,⟨243,244,132,0⟩,⟨244,245,131,0⟩,⟨245,246,130,0⟩,⟨246,247,129,0⟩,⟨247,249,127,0⟩,⟨249,250,125,0⟩,⟨250,251,124,0⟩,⟨251,252,123,0⟩,⟨252,253,122,0⟩,⟨253,254,121,0⟩,⟨254,255,120,0⟩,⟨255,256,119,0⟩] :=
  join b011_232_243 b011_243_255

theorem b011_255_256 : Done 3 34 [⟨256,257,118,0⟩] :=
  one (R := 118) r011_993

theorem b011_256_257 : Done 3 34 [⟨257,259,116,0⟩] :=
  one (R := 116) r011_994

theorem b011_257_258 : Done 3 34 [⟨259,261,114,0⟩] :=
  one (R := 114) r011_995

theorem b011_256_258 : Done 3 34 [⟨257,259,116,0⟩,⟨259,261,114,0⟩] :=
  join b011_256_257 b011_257_258

theorem b011_255_258 : Done 3 34 [⟨256,257,118,0⟩,⟨257,259,116,0⟩,⟨259,261,114,0⟩] :=
  join b011_255_256 b011_256_258

theorem b011_258_259 : Done 3 34 [⟨261,262,113,0⟩] :=
  one (R := 113) r011_996

theorem b011_259_260 : Done 3 34 [⟨262,263,112,0⟩] :=
  one (R := 112) r011_997

theorem b011_260_261 : Done 3 34 [⟨263,264,111,0⟩] :=
  one (R := 111) r011_998

theorem b011_259_261 : Done 3 34 [⟨262,263,112,0⟩,⟨263,264,111,0⟩] :=
  join b011_259_260 b011_260_261

theorem b011_258_261 : Done 3 34 [⟨261,262,113,0⟩,⟨262,263,112,0⟩,⟨263,264,111,0⟩] :=
  join b011_258_259 b011_259_261

theorem b011_255_261 : Done 3 34 [⟨256,257,118,0⟩,⟨257,259,116,0⟩,⟨259,261,114,0⟩,⟨261,262,113,0⟩,⟨262,263,112,0⟩,⟨263,264,111,0⟩] :=
  join b011_255_258 b011_258_261

theorem b011_261_262 : Done 3 34 [⟨264,265,110,0⟩] :=
  one (R := 110) r011_999

theorem b011_262_263 : Done 3 34 [⟨265,266,109,0⟩] :=
  one (R := 109) r011_1000

theorem b011_263_264 : Done 3 34 [⟨266,267,108,0⟩] :=
  one (R := 108) r011_1001

theorem b011_262_264 : Done 3 34 [⟨265,266,109,0⟩,⟨266,267,108,0⟩] :=
  join b011_262_263 b011_263_264

theorem b011_261_264 : Done 3 34 [⟨264,265,110,0⟩,⟨265,266,109,0⟩,⟨266,267,108,0⟩] :=
  join b011_261_262 b011_262_264

theorem b011_264_265 : Done 3 34 [⟨267,268,107,0⟩] :=
  one (R := 107) r011_1002

theorem b011_265_266 : Done 3 34 [⟨268,269,106,0⟩] :=
  one (R := 106) r011_1003

theorem b011_266_267 : Done 3 34 [⟨269,271,105,0⟩] :=
  one (R := 105) r011_1004

theorem b011_265_267 : Done 3 34 [⟨268,269,106,0⟩,⟨269,271,105,0⟩] :=
  join b011_265_266 b011_266_267

theorem b011_264_267 : Done 3 34 [⟨267,268,107,0⟩,⟨268,269,106,0⟩,⟨269,271,105,0⟩] :=
  join b011_264_265 b011_265_267

theorem b011_261_267 : Done 3 34 [⟨264,265,110,0⟩,⟨265,266,109,0⟩,⟨266,267,108,0⟩,⟨267,268,107,0⟩,⟨268,269,106,0⟩,⟨269,271,105,0⟩] :=
  join b011_261_264 b011_264_267

theorem b011_255_267 : Done 3 34 [⟨256,257,118,0⟩,⟨257,259,116,0⟩,⟨259,261,114,0⟩,⟨261,262,113,0⟩,⟨262,263,112,0⟩,⟨263,264,111,0⟩,⟨264,265,110,0⟩,⟨265,266,109,0⟩,⟨266,267,108,0⟩,⟨267,268,107,0⟩,⟨268,269,106,0⟩,⟨269,271,105,0⟩] :=
  join b011_255_261 b011_261_267

theorem b011_267_268 : Done 3 34 [⟨271,272,104,0⟩] :=
  one (R := 104) r011_1005

theorem b011_268_269 : Done 3 34 [⟨272,273,103,0⟩] :=
  one (R := 103) r011_1006

theorem b011_269_270 : Done 3 34 [⟨273,275,102,0⟩] :=
  one (R := 102) r011_1007

theorem b011_268_270 : Done 3 34 [⟨272,273,103,0⟩,⟨273,275,102,0⟩] :=
  join b011_268_269 b011_269_270

theorem b011_267_270 : Done 3 34 [⟨271,272,104,0⟩,⟨272,273,103,0⟩,⟨273,275,102,0⟩] :=
  join b011_267_268 b011_268_270

theorem b011_270_271 : Done 3 34 [⟨275,277,101,0⟩] :=
  one (R := 101) r011_1008

theorem b011_271_272 : Done 3 34 [⟨277,279,100,0⟩] :=
  one (R := 100) r011_1009

theorem b011_272_273 : Done 3 34 [⟨279,281,99,0⟩] :=
  one (R := 99) r011_1010

theorem b011_271_273 : Done 3 34 [⟨277,279,100,0⟩,⟨279,281,99,0⟩] :=
  join b011_271_272 b011_272_273

theorem b011_270_273 : Done 3 34 [⟨275,277,101,0⟩,⟨277,279,100,0⟩,⟨279,281,99,0⟩] :=
  join b011_270_271 b011_271_273

theorem b011_267_273 : Done 3 34 [⟨271,272,104,0⟩,⟨272,273,103,0⟩,⟨273,275,102,0⟩,⟨275,277,101,0⟩,⟨277,279,100,0⟩,⟨279,281,99,0⟩] :=
  join b011_267_270 b011_270_273

theorem b011_273_274 : Done 3 34 [⟨281,283,98,0⟩] :=
  one (R := 98) r011_1011

theorem b011_274_275 : Done 3 34 [⟨283,285,97,0⟩] :=
  one (R := 97) r011_1012

theorem b011_275_276 : Done 3 34 [⟨285,287,96,0⟩] :=
  one (R := 96) r011_1013

theorem b011_274_276 : Done 3 34 [⟨283,285,97,0⟩,⟨285,287,96,0⟩] :=
  join b011_274_275 b011_275_276

theorem b011_273_276 : Done 3 34 [⟨281,283,98,0⟩,⟨283,285,97,0⟩,⟨285,287,96,0⟩] :=
  join b011_273_274 b011_274_276

theorem b011_276_277 : Done 3 34 [⟨287,289,95,0⟩] :=
  one (R := 95) r011_1014

theorem b011_277_278 : Done 3 34 [⟨289,291,94,0⟩] :=
  one (R := 94) r011_1015

theorem b011_278_279 : Done 3 34 [⟨291,293,93,0⟩] :=
  one (R := 93) r011_1016

theorem b011_277_279 : Done 3 34 [⟨289,291,94,0⟩,⟨291,293,93,0⟩] :=
  join b011_277_278 b011_278_279

theorem b011_276_279 : Done 3 34 [⟨287,289,95,0⟩,⟨289,291,94,0⟩,⟨291,293,93,0⟩] :=
  join b011_276_277 b011_277_279

theorem b011_273_279 : Done 3 34 [⟨281,283,98,0⟩,⟨283,285,97,0⟩,⟨285,287,96,0⟩,⟨287,289,95,0⟩,⟨289,291,94,0⟩,⟨291,293,93,0⟩] :=
  join b011_273_276 b011_276_279

theorem b011_267_279 : Done 3 34 [⟨271,272,104,0⟩,⟨272,273,103,0⟩,⟨273,275,102,0⟩,⟨275,277,101,0⟩,⟨277,279,100,0⟩,⟨279,281,99,0⟩,⟨281,283,98,0⟩,⟨283,285,97,0⟩,⟨285,287,96,0⟩,⟨287,289,95,0⟩,⟨289,291,94,0⟩,⟨291,293,93,0⟩] :=
  join b011_267_273 b011_273_279

theorem b011_255_279 : Done 3 34 [⟨256,257,118,0⟩,⟨257,259,116,0⟩,⟨259,261,114,0⟩,⟨261,262,113,0⟩,⟨262,263,112,0⟩,⟨263,264,111,0⟩,⟨264,265,110,0⟩,⟨265,266,109,0⟩,⟨266,267,108,0⟩,⟨267,268,107,0⟩,⟨268,269,106,0⟩,⟨269,271,105,0⟩,⟨271,272,104,0⟩,⟨272,273,103,0⟩,⟨273,275,102,0⟩,⟨275,277,101,0⟩,⟨277,279,100,0⟩,⟨279,281,99,0⟩,⟨281,283,98,0⟩,⟨283,285,97,0⟩,⟨285,287,96,0⟩,⟨287,289,95,0⟩,⟨289,291,94,0⟩,⟨291,293,93,0⟩] :=
  join b011_255_267 b011_267_279

theorem b011_232_279 : Done 3 34 [⟨232,233,147,0⟩,⟨233,234,145,0⟩,⟨234,235,144,0⟩,⟨235,236,143,0⟩,⟨236,237,142,0⟩,⟨237,238,140,0⟩,⟨238,239,139,0⟩,⟨239,240,137,0⟩,⟨240,241,136,0⟩,⟨241,242,135,0⟩,⟨242,243,134,0⟩,⟨243,244,132,0⟩,⟨244,245,131,0⟩,⟨245,246,130,0⟩,⟨246,247,129,0⟩,⟨247,249,127,0⟩,⟨249,250,125,0⟩,⟨250,251,124,0⟩,⟨251,252,123,0⟩,⟨252,253,122,0⟩,⟨253,254,121,0⟩,⟨254,255,120,0⟩,⟨255,256,119,0⟩,⟨256,257,118,0⟩,⟨257,259,116,0⟩,⟨259,261,114,0⟩,⟨261,262,113,0⟩,⟨262,263,112,0⟩,⟨263,264,111,0⟩,⟨264,265,110,0⟩,⟨265,266,109,0⟩,⟨266,267,108,0⟩,⟨267,268,107,0⟩,⟨268,269,106,0⟩,⟨269,271,105,0⟩,⟨271,272,104,0⟩,⟨272,273,103,0⟩,⟨273,275,102,0⟩,⟨275,277,101,0⟩,⟨277,279,100,0⟩,⟨279,281,99,0⟩,⟨281,283,98,0⟩,⟨283,285,97,0⟩,⟨285,287,96,0⟩,⟨287,289,95,0⟩,⟨289,291,94,0⟩,⟨291,293,93,0⟩] :=
  join b011_232_255 b011_255_279

theorem b011_186_279 : Done 3 34 [⟨186,187,242,0⟩,⟨187,188,238,0⟩,⟨188,189,236,0⟩,⟨189,190,233,0⟩,⟨190,191,231,0⟩,⟨191,192,227,0⟩,⟨192,193,225,0⟩,⟨193,194,222,0⟩,⟨194,195,220,0⟩,⟨195,196,217,0⟩,⟨196,197,215,0⟩,⟨197,198,212,0⟩,⟨198,199,210,0⟩,⟨199,200,207,0⟩,⟨200,201,206,0⟩,⟨201,202,203,0⟩,⟨202,203,201,0⟩,⟨203,204,198,0⟩,⟨204,205,197,0⟩,⟨205,206,194,0⟩,⟨206,207,192,0⟩,⟨207,208,190,0⟩,⟨208,209,188,0⟩,⟨209,210,186,0⟩,⟨210,211,184,0⟩,⟨211,212,182,0⟩,⟨212,213,180,0⟩,⟨213,214,178,0⟩,⟨214,215,177,0⟩,⟨215,216,174,0⟩,⟨216,217,173,0⟩,⟨217,218,171,0⟩,⟨218,219,169,0⟩,⟨219,220,167,0⟩,⟨220,221,166,0⟩,⟨221,222,164,0⟩,⟨222,223,163,0⟩,⟨223,224,160,0⟩,⟨224,225,159,0⟩,⟨225,226,157,0⟩,⟨226,227,156,0⟩,⟨227,228,154,0⟩,⟨228,229,153,0⟩,⟨229,230,151,0⟩,⟨230,231,150,0⟩,⟨231,232,148,0⟩,⟨232,233,147,0⟩,⟨233,234,145,0⟩,⟨234,235,144,0⟩,⟨235,236,143,0⟩,⟨236,237,142,0⟩,⟨237,238,140,0⟩,⟨238,239,139,0⟩,⟨239,240,137,0⟩,⟨240,241,136,0⟩,⟨241,242,135,0⟩,⟨242,243,134,0⟩,⟨243,244,132,0⟩,⟨244,245,131,0⟩,⟨245,246,130,0⟩,⟨246,247,129,0⟩,⟨247,249,127,0⟩,⟨249,250,125,0⟩,⟨250,251,124,0⟩,⟨251,252,123,0⟩,⟨252,253,122,0⟩,⟨253,254,121,0⟩,⟨254,255,120,0⟩,⟨255,256,119,0⟩,⟨256,257,118,0⟩,⟨257,259,116,0⟩,⟨259,261,114,0⟩,⟨261,262,113,0⟩,⟨262,263,112,0⟩,⟨263,264,111,0⟩,⟨264,265,110,0⟩,⟨265,266,109,0⟩,⟨266,267,108,0⟩,⟨267,268,107,0⟩,⟨268,269,106,0⟩,⟨269,271,105,0⟩,⟨271,272,104,0⟩,⟨272,273,103,0⟩,⟨273,275,102,0⟩,⟨275,277,101,0⟩,⟨277,279,100,0⟩,⟨279,281,99,0⟩,⟨281,283,98,0⟩,⟨283,285,97,0⟩,⟨285,287,96,0⟩,⟨287,289,95,0⟩,⟨289,291,94,0⟩,⟨291,293,93,0⟩] :=
  join b011_186_232 b011_232_279

theorem b011_279_280 : Done 3 34 [⟨293,295,92,0⟩] :=
  one (R := 92) r011_1017

theorem b011_280_281 : Done 3 34 [⟨295,297,91,0⟩] :=
  one (R := 91) r011_1018

theorem b011_279_281 : Done 3 34 [⟨293,295,92,0⟩,⟨295,297,91,0⟩] :=
  join b011_279_280 b011_280_281

theorem b011_281_282 : Done 3 34 [⟨297,299,90,0⟩] :=
  one (R := 90) r011_1019

theorem b011_282_283 : Done 3 34 [⟨299,301,89,0⟩] :=
  one (R := 89) r011_1020

theorem b011_283_284 : Done 3 34 [⟨301,304,88,0⟩] :=
  one (R := 88) r011_1021

theorem b011_282_284 : Done 3 34 [⟨299,301,89,0⟩,⟨301,304,88,0⟩] :=
  join b011_282_283 b011_283_284

theorem b011_281_284 : Done 3 34 [⟨297,299,90,0⟩,⟨299,301,89,0⟩,⟨301,304,88,0⟩] :=
  join b011_281_282 b011_282_284

theorem b011_279_284 : Done 3 34 [⟨293,295,92,0⟩,⟨295,297,91,0⟩,⟨297,299,90,0⟩,⟨299,301,89,0⟩,⟨301,304,88,0⟩] :=
  join b011_279_281 b011_281_284

theorem b011_284_285 : Done 3 34 [⟨304,306,87,0⟩] :=
  one (R := 87) r011_1022

theorem b011_285_286 : Done 3 34 [⟨306,309,86,0⟩] :=
  one (R := 86) r011_1023

theorem b011_286_287 : Done 3 34 [⟨309,311,85,0⟩] :=
  one (R := 85) r011_1024

theorem b011_285_287 : Done 3 34 [⟨306,309,86,0⟩,⟨309,311,85,0⟩] :=
  join b011_285_286 b011_286_287

theorem b011_284_287 : Done 3 34 [⟨304,306,87,0⟩,⟨306,309,86,0⟩,⟨309,311,85,0⟩] :=
  join b011_284_285 b011_285_287

theorem b011_287_288 : Done 3 34 [⟨311,313,84,0⟩] :=
  one (R := 84) r011_1025

theorem b011_288_289 : Done 3 34 [⟨313,316,83,0⟩] :=
  one (R := 83) r011_1026

theorem b011_289_290 : Done 3 34 [⟨316,319,82,0⟩] :=
  one (R := 82) r011_1027

theorem b011_288_290 : Done 3 34 [⟨313,316,83,0⟩,⟨316,319,82,0⟩] :=
  join b011_288_289 b011_289_290

theorem b011_287_290 : Done 3 34 [⟨311,313,84,0⟩,⟨313,316,83,0⟩,⟨316,319,82,0⟩] :=
  join b011_287_288 b011_288_290

theorem b011_284_290 : Done 3 34 [⟨304,306,87,0⟩,⟨306,309,86,0⟩,⟨309,311,85,0⟩,⟨311,313,84,0⟩,⟨313,316,83,0⟩,⟨316,319,82,0⟩] :=
  join b011_284_287 b011_287_290

theorem b011_279_290 : Done 3 34 [⟨293,295,92,0⟩,⟨295,297,91,0⟩,⟨297,299,90,0⟩,⟨299,301,89,0⟩,⟨301,304,88,0⟩,⟨304,306,87,0⟩,⟨306,309,86,0⟩,⟨309,311,85,0⟩,⟨311,313,84,0⟩,⟨313,316,83,0⟩,⟨316,319,82,0⟩] :=
  join b011_279_284 b011_284_290

theorem b011_290_291 : Done 3 34 [⟨319,321,81,0⟩] :=
  one (R := 81) r011_1028

theorem b011_291_292 : Done 3 34 [⟨321,324,80,0⟩] :=
  one (R := 80) r011_1029

theorem b011_292_293 : Done 3 34 [⟨324,327,79,0⟩] :=
  one (R := 79) r011_1030

theorem b011_291_293 : Done 3 34 [⟨321,324,80,0⟩,⟨324,327,79,0⟩] :=
  join b011_291_292 b011_292_293

theorem b011_290_293 : Done 3 34 [⟨319,321,81,0⟩,⟨321,324,80,0⟩,⟨324,327,79,0⟩] :=
  join b011_290_291 b011_291_293

theorem b011_293_294 : Done 3 34 [⟨327,329,78,0⟩] :=
  one (R := 78) r011_1031

theorem b011_294_295 : Done 3 34 [⟨329,332,77,0⟩] :=
  one (R := 77) r011_1032

theorem b011_295_296 : Done 3 34 [⟨332,335,76,0⟩] :=
  one (R := 76) r011_1033

theorem b011_294_296 : Done 3 34 [⟨329,332,77,0⟩,⟨332,335,76,0⟩] :=
  join b011_294_295 b011_295_296

theorem b011_293_296 : Done 3 34 [⟨327,329,78,0⟩,⟨329,332,77,0⟩,⟨332,335,76,0⟩] :=
  join b011_293_294 b011_294_296

theorem b011_290_296 : Done 3 34 [⟨319,321,81,0⟩,⟨321,324,80,0⟩,⟨324,327,79,0⟩,⟨327,329,78,0⟩,⟨329,332,77,0⟩,⟨332,335,76,0⟩] :=
  join b011_290_293 b011_293_296

theorem b011_296_297 : Done 3 34 [⟨335,338,75,0⟩] :=
  one (R := 75) r011_1034

theorem b011_297_298 : Done 3 34 [⟨338,341,74,0⟩] :=
  one (R := 74) r011_1035

theorem b011_298_299 : Done 3 34 [⟨341,344,73,0⟩] :=
  one (R := 73) r011_1036

theorem b011_297_299 : Done 3 34 [⟨338,341,74,0⟩,⟨341,344,73,0⟩] :=
  join b011_297_298 b011_298_299

theorem b011_296_299 : Done 3 34 [⟨335,338,75,0⟩,⟨338,341,74,0⟩,⟨341,344,73,0⟩] :=
  join b011_296_297 b011_297_299

theorem b011_299_300 : Done 3 34 [⟨344,347,72,0⟩] :=
  one (R := 72) r011_1037

theorem b011_300_301 : Done 3 34 [⟨347,351,71,0⟩] :=
  one (R := 71) r011_1038

theorem b011_301_302 : Done 3 34 [⟨351,354,70,0⟩] :=
  one (R := 70) r011_1039

theorem b011_300_302 : Done 3 34 [⟨347,351,71,0⟩,⟨351,354,70,0⟩] :=
  join b011_300_301 b011_301_302

theorem b011_299_302 : Done 3 34 [⟨344,347,72,0⟩,⟨347,351,71,0⟩,⟨351,354,70,0⟩] :=
  join b011_299_300 b011_300_302

theorem b011_296_302 : Done 3 34 [⟨335,338,75,0⟩,⟨338,341,74,0⟩,⟨341,344,73,0⟩,⟨344,347,72,0⟩,⟨347,351,71,0⟩,⟨351,354,70,0⟩] :=
  join b011_296_299 b011_299_302

theorem b011_290_302 : Done 3 34 [⟨319,321,81,0⟩,⟨321,324,80,0⟩,⟨324,327,79,0⟩,⟨327,329,78,0⟩,⟨329,332,77,0⟩,⟨332,335,76,0⟩,⟨335,338,75,0⟩,⟨338,341,74,0⟩,⟨341,344,73,0⟩,⟨344,347,72,0⟩,⟨347,351,71,0⟩,⟨351,354,70,0⟩] :=
  join b011_290_296 b011_296_302

theorem b011_279_302 : Done 3 34 [⟨293,295,92,0⟩,⟨295,297,91,0⟩,⟨297,299,90,0⟩,⟨299,301,89,0⟩,⟨301,304,88,0⟩,⟨304,306,87,0⟩,⟨306,309,86,0⟩,⟨309,311,85,0⟩,⟨311,313,84,0⟩,⟨313,316,83,0⟩,⟨316,319,82,0⟩,⟨319,321,81,0⟩,⟨321,324,80,0⟩,⟨324,327,79,0⟩,⟨327,329,78,0⟩,⟨329,332,77,0⟩,⟨332,335,76,0⟩,⟨335,338,75,0⟩,⟨338,341,74,0⟩,⟨341,344,73,0⟩,⟨344,347,72,0⟩,⟨347,351,71,0⟩,⟨351,354,70,0⟩] :=
  join b011_279_290 b011_290_302

theorem b011_302_303 : Done 3 34 [⟨354,357,69,0⟩] :=
  one (R := 69) r011_1040

theorem b011_303_304 : Done 3 34 [⟨357,361,68,0⟩] :=
  one (R := 68) r011_1041

theorem b011_302_304 : Done 3 34 [⟨354,357,69,0⟩,⟨357,361,68,0⟩] :=
  join b011_302_303 b011_303_304

theorem b011_304_305 : Done 3 34 [⟨361,365,67,0⟩] :=
  one (R := 67) r011_1042

theorem b011_305_306 : Done 3 34 [⟨365,368,66,0⟩] :=
  one (R := 66) r011_1043

theorem b011_306_307 : Done 3 34 [⟨368,372,65,0⟩] :=
  one (R := 65) r011_1044

theorem b011_305_307 : Done 3 34 [⟨365,368,66,0⟩,⟨368,372,65,0⟩] :=
  join b011_305_306 b011_306_307

theorem b011_304_307 : Done 3 34 [⟨361,365,67,0⟩,⟨365,368,66,0⟩,⟨368,372,65,0⟩] :=
  join b011_304_305 b011_305_307

theorem b011_302_307 : Done 3 34 [⟨354,357,69,0⟩,⟨357,361,68,0⟩,⟨361,365,67,0⟩,⟨365,368,66,0⟩,⟨368,372,65,0⟩] :=
  join b011_302_304 b011_304_307

theorem b011_307_308 : Done 3 34 [⟨372,376,64,0⟩] :=
  one (R := 64) r011_1045

theorem b011_308_309 : Done 3 34 [⟨376,379,63,0⟩] :=
  one (R := 63) r011_1046

theorem b011_309_310 : Done 3 34 [⟨379,384,62,0⟩] :=
  one (R := 62) r011_1047

theorem b011_308_310 : Done 3 34 [⟨376,379,63,0⟩,⟨379,384,62,0⟩] :=
  join b011_308_309 b011_309_310

theorem b011_307_310 : Done 3 34 [⟨372,376,64,0⟩,⟨376,379,63,0⟩,⟨379,384,62,0⟩] :=
  join b011_307_308 b011_308_310

theorem b011_310_311 : Done 3 34 [⟨384,388,61,0⟩] :=
  one (R := 61) r011_1048

theorem b011_311_312 : Done 3 34 [⟨388,392,60,0⟩] :=
  one (R := 60) r011_1049

theorem b011_312_313 : Done 3 34 [⟨392,397,59,0⟩] :=
  one (R := 59) r011_1050

theorem b011_311_313 : Done 3 34 [⟨388,392,60,0⟩,⟨392,397,59,0⟩] :=
  join b011_311_312 b011_312_313

theorem b011_310_313 : Done 3 34 [⟨384,388,61,0⟩,⟨388,392,60,0⟩,⟨392,397,59,0⟩] :=
  join b011_310_311 b011_311_313

theorem b011_307_313 : Done 3 34 [⟨372,376,64,0⟩,⟨376,379,63,0⟩,⟨379,384,62,0⟩,⟨384,388,61,0⟩,⟨388,392,60,0⟩,⟨392,397,59,0⟩] :=
  join b011_307_310 b011_310_313

theorem b011_302_313 : Done 3 34 [⟨354,357,69,0⟩,⟨357,361,68,0⟩,⟨361,365,67,0⟩,⟨365,368,66,0⟩,⟨368,372,65,0⟩,⟨372,376,64,0⟩,⟨376,379,63,0⟩,⟨379,384,62,0⟩,⟨384,388,61,0⟩,⟨388,392,60,0⟩,⟨392,397,59,0⟩] :=
  join b011_302_307 b011_307_313

theorem b011_313_314 : Done 3 34 [⟨397,401,58,0⟩] :=
  one (R := 58) r011_1051

theorem b011_314_315 : Done 3 34 [⟨401,406,57,0⟩] :=
  one (R := 57) r011_1052

theorem b011_315_316 : Done 3 34 [⟨406,411,56,0⟩] :=
  one (R := 56) r011_1053

theorem b011_314_316 : Done 3 34 [⟨401,406,57,0⟩,⟨406,411,56,0⟩] :=
  join b011_314_315 b011_315_316

theorem b011_313_316 : Done 3 34 [⟨397,401,58,0⟩,⟨401,406,57,0⟩,⟨406,411,56,0⟩] :=
  join b011_313_314 b011_314_316

theorem b011_316_317 : Done 3 34 [⟨411,415,55,0⟩] :=
  one (R := 55) r011_1054

theorem b011_317_318 : Done 3 34 [⟨415,421,54,0⟩] :=
  one (R := 54) r011_1055

theorem b011_318_319 : Done 3 34 [⟨421,426,53,0⟩] :=
  one (R := 53) r011_1056

theorem b011_317_319 : Done 3 34 [⟨415,421,54,0⟩,⟨421,426,53,0⟩] :=
  join b011_317_318 b011_318_319

theorem b011_316_319 : Done 3 34 [⟨411,415,55,0⟩,⟨415,421,54,0⟩,⟨421,426,53,0⟩] :=
  join b011_316_317 b011_317_319

theorem b011_313_319 : Done 3 34 [⟨397,401,58,0⟩,⟨401,406,57,0⟩,⟨406,411,56,0⟩,⟨411,415,55,0⟩,⟨415,421,54,0⟩,⟨421,426,53,0⟩] :=
  join b011_313_316 b011_316_319

theorem b011_319_320 : Done 3 34 [⟨426,431,52,0⟩] :=
  one (R := 52) r011_1057

theorem b011_320_321 : Done 3 34 [⟨431,437,51,0⟩] :=
  one (R := 51) r011_1058

theorem b011_321_322 : Done 3 34 [⟨437,443,50,0⟩] :=
  one (R := 50) r011_1059

theorem b011_320_322 : Done 3 34 [⟨431,437,51,0⟩,⟨437,443,50,0⟩] :=
  join b011_320_321 b011_321_322

theorem b011_319_322 : Done 3 34 [⟨426,431,52,0⟩,⟨431,437,51,0⟩,⟨437,443,50,0⟩] :=
  join b011_319_320 b011_320_322

theorem b011_322_323 : Done 3 34 [⟨443,449,49,0⟩] :=
  one (R := 49) r011_1060

theorem b011_323_324 : Done 3 34 [⟨449,455,48,0⟩] :=
  one (R := 48) r011_1061

theorem b011_324_325 : Done 3 34 [⟨455,461,47,0⟩] :=
  one (R := 47) r011_1062

theorem b011_323_325 : Done 3 34 [⟨449,455,48,0⟩,⟨455,461,47,0⟩] :=
  join b011_323_324 b011_324_325

theorem b011_322_325 : Done 3 34 [⟨443,449,49,0⟩,⟨449,455,48,0⟩,⟨455,461,47,0⟩] :=
  join b011_322_323 b011_323_325

theorem b011_319_325 : Done 3 34 [⟨426,431,52,0⟩,⟨431,437,51,0⟩,⟨437,443,50,0⟩,⟨443,449,49,0⟩,⟨449,455,48,0⟩,⟨455,461,47,0⟩] :=
  join b011_319_322 b011_322_325

theorem b011_313_325 : Done 3 34 [⟨397,401,58,0⟩,⟨401,406,57,0⟩,⟨406,411,56,0⟩,⟨411,415,55,0⟩,⟨415,421,54,0⟩,⟨421,426,53,0⟩,⟨426,431,52,0⟩,⟨431,437,51,0⟩,⟨437,443,50,0⟩,⟨443,449,49,0⟩,⟨449,455,48,0⟩,⟨455,461,47,0⟩] :=
  join b011_313_319 b011_319_325

theorem b011_302_325 : Done 3 34 [⟨354,357,69,0⟩,⟨357,361,68,0⟩,⟨361,365,67,0⟩,⟨365,368,66,0⟩,⟨368,372,65,0⟩,⟨372,376,64,0⟩,⟨376,379,63,0⟩,⟨379,384,62,0⟩,⟨384,388,61,0⟩,⟨388,392,60,0⟩,⟨392,397,59,0⟩,⟨397,401,58,0⟩,⟨401,406,57,0⟩,⟨406,411,56,0⟩,⟨411,415,55,0⟩,⟨415,421,54,0⟩,⟨421,426,53,0⟩,⟨426,431,52,0⟩,⟨431,437,51,0⟩,⟨437,443,50,0⟩,⟨443,449,49,0⟩,⟨449,455,48,0⟩,⟨455,461,47,0⟩] :=
  join b011_302_313 b011_313_325

theorem b011_279_325 : Done 3 34 [⟨293,295,92,0⟩,⟨295,297,91,0⟩,⟨297,299,90,0⟩,⟨299,301,89,0⟩,⟨301,304,88,0⟩,⟨304,306,87,0⟩,⟨306,309,86,0⟩,⟨309,311,85,0⟩,⟨311,313,84,0⟩,⟨313,316,83,0⟩,⟨316,319,82,0⟩,⟨319,321,81,0⟩,⟨321,324,80,0⟩,⟨324,327,79,0⟩,⟨327,329,78,0⟩,⟨329,332,77,0⟩,⟨332,335,76,0⟩,⟨335,338,75,0⟩,⟨338,341,74,0⟩,⟨341,344,73,0⟩,⟨344,347,72,0⟩,⟨347,351,71,0⟩,⟨351,354,70,0⟩,⟨354,357,69,0⟩,⟨357,361,68,0⟩,⟨361,365,67,0⟩,⟨365,368,66,0⟩,⟨368,372,65,0⟩,⟨372,376,64,0⟩,⟨376,379,63,0⟩,⟨379,384,62,0⟩,⟨384,388,61,0⟩,⟨388,392,60,0⟩,⟨392,397,59,0⟩,⟨397,401,58,0⟩,⟨401,406,57,0⟩,⟨406,411,56,0⟩,⟨411,415,55,0⟩,⟨415,421,54,0⟩,⟨421,426,53,0⟩,⟨426,431,52,0⟩,⟨431,437,51,0⟩,⟨437,443,50,0⟩,⟨443,449,49,0⟩,⟨449,455,48,0⟩,⟨455,461,47,0⟩] :=
  join b011_279_302 b011_302_325

theorem b011_325_326 : Done 3 34 [⟨461,468,46,0⟩] :=
  one (R := 46) r011_1063

theorem b011_326_327 : Done 3 34 [⟨468,475,45,0⟩] :=
  one (R := 45) r011_1064

theorem b011_325_327 : Done 3 34 [⟨461,468,46,0⟩,⟨468,475,45,0⟩] :=
  join b011_325_326 b011_326_327

theorem b011_327_328 : Done 3 34 [⟨475,482,44,0⟩] :=
  one (R := 44) r011_1065

theorem b011_328_329 : Done 3 34 [⟨482,490,43,0⟩] :=
  one (R := 43) r011_1066

theorem b011_329_330 : Done 3 34 [⟨490,497,42,0⟩] :=
  one (R := 42) r011_1067

theorem b011_328_330 : Done 3 34 [⟨482,490,43,0⟩,⟨490,497,42,0⟩] :=
  join b011_328_329 b011_329_330

theorem b011_327_330 : Done 3 34 [⟨475,482,44,0⟩,⟨482,490,43,0⟩,⟨490,497,42,0⟩] :=
  join b011_327_328 b011_328_330

theorem b011_325_330 : Done 3 34 [⟨461,468,46,0⟩,⟨468,475,45,0⟩,⟨475,482,44,0⟩,⟨482,490,43,0⟩,⟨490,497,42,0⟩] :=
  join b011_325_327 b011_327_330

theorem b011_330_331 : Done 3 34 [⟨497,505,41,0⟩] :=
  one (R := 41) r011_1068

theorem b011_331_332 : Done 3 34 [⟨505,514,40,0⟩] :=
  one (R := 40) r011_1069

theorem b011_332_333 : Done 3 34 [⟨514,523,39,0⟩] :=
  one (R := 39) r011_1070

theorem b011_331_333 : Done 3 34 [⟨505,514,40,0⟩,⟨514,523,39,0⟩] :=
  join b011_331_332 b011_332_333

theorem b011_330_333 : Done 3 34 [⟨497,505,41,0⟩,⟨505,514,40,0⟩,⟨514,523,39,0⟩] :=
  join b011_330_331 b011_331_333

theorem b011_333_334 : Done 3 34 [⟨523,532,38,0⟩] :=
  one (R := 38) r011_1071

theorem b011_334_335 : Done 3 34 [⟨532,541,37,0⟩] :=
  one (R := 37) r011_1072

theorem b011_335_336 : Done 3 34 [⟨541,551,36,0⟩] :=
  one (R := 36) r011_1073

theorem b011_334_336 : Done 3 34 [⟨532,541,37,0⟩,⟨541,551,36,0⟩] :=
  join b011_334_335 b011_335_336

theorem b011_333_336 : Done 3 34 [⟨523,532,38,0⟩,⟨532,541,37,0⟩,⟨541,551,36,0⟩] :=
  join b011_333_334 b011_334_336

theorem b011_330_336 : Done 3 34 [⟨497,505,41,0⟩,⟨505,514,40,0⟩,⟨514,523,39,0⟩,⟨523,532,38,0⟩,⟨532,541,37,0⟩,⟨541,551,36,0⟩] :=
  join b011_330_333 b011_333_336

theorem b011_325_336 : Done 3 34 [⟨461,468,46,0⟩,⟨468,475,45,0⟩,⟨475,482,44,0⟩,⟨482,490,43,0⟩,⟨490,497,42,0⟩,⟨497,505,41,0⟩,⟨505,514,40,0⟩,⟨514,523,39,0⟩,⟨523,532,38,0⟩,⟨532,541,37,0⟩,⟨541,551,36,0⟩] :=
  join b011_325_330 b011_330_336

theorem b011_336_337 : Done 3 34 [⟨551,562,35,0⟩] :=
  one (R := 35) r011_1074

theorem b011_337_338 : Done 3 34 [⟨562,573,34,0⟩] :=
  one (R := 34) r011_1075

theorem b011_338_339 : Done 3 34 [⟨573,584,33,0⟩] :=
  one (R := 33) r011_1076

theorem b011_337_339 : Done 3 34 [⟨562,573,34,0⟩,⟨573,584,33,0⟩] :=
  join b011_337_338 b011_338_339

theorem b011_336_339 : Done 3 34 [⟨551,562,35,0⟩,⟨562,573,34,0⟩,⟨573,584,33,0⟩] :=
  join b011_336_337 b011_337_339

theorem b011_339_340 : Done 3 34 [⟨584,597,32,0⟩] :=
  one (R := 32) r011_1077

theorem b011_340_341 : Done 3 34 [⟨597,609,31,0⟩] :=
  one (R := 31) r011_1078

theorem b011_341_342 : Done 3 34 [⟨609,623,30,0⟩] :=
  one (R := 30) r011_1079

theorem b011_340_342 : Done 3 34 [⟨597,609,31,0⟩,⟨609,623,30,0⟩] :=
  join b011_340_341 b011_341_342

theorem b011_339_342 : Done 3 34 [⟨584,597,32,0⟩,⟨597,609,31,0⟩,⟨609,623,30,0⟩] :=
  join b011_339_340 b011_340_342

theorem b011_336_342 : Done 3 34 [⟨551,562,35,0⟩,⟨562,573,34,0⟩,⟨573,584,33,0⟩,⟨584,597,32,0⟩,⟨597,609,31,0⟩,⟨609,623,30,0⟩] :=
  join b011_336_339 b011_339_342

theorem b011_342_343 : Done 3 34 [⟨623,637,29,0⟩] :=
  one (R := 29) r011_1080

theorem b011_343_344 : Done 3 34 [⟨637,652,28,0⟩] :=
  one (R := 28) r011_1081

theorem b011_344_345 : Done 3 34 [⟨652,668,27,0⟩] :=
  one (R := 27) r011_1082

theorem b011_343_345 : Done 3 34 [⟨637,652,28,0⟩,⟨652,668,27,0⟩] :=
  join b011_343_344 b011_344_345

theorem b011_342_345 : Done 3 34 [⟨623,637,29,0⟩,⟨637,652,28,0⟩,⟨652,668,27,0⟩] :=
  join b011_342_343 b011_343_345

theorem b011_345_346 : Done 3 34 [⟨668,685,26,0⟩] :=
  one (R := 26) r011_1083

theorem b011_346_347 : Done 3 34 [⟨685,703,25,0⟩] :=
  one (R := 25) r011_1084

theorem b011_347_348 : Done 3 34 [⟨703,723,24,0⟩] :=
  one (R := 24) r011_1085

theorem b011_346_348 : Done 3 34 [⟨685,703,25,0⟩,⟨703,723,24,0⟩] :=
  join b011_346_347 b011_347_348

theorem b011_345_348 : Done 3 34 [⟨668,685,26,0⟩,⟨685,703,25,0⟩,⟨703,723,24,0⟩] :=
  join b011_345_346 b011_346_348

theorem b011_342_348 : Done 3 34 [⟨623,637,29,0⟩,⟨637,652,28,0⟩,⟨652,668,27,0⟩,⟨668,685,26,0⟩,⟨685,703,25,0⟩,⟨703,723,24,0⟩] :=
  join b011_342_345 b011_345_348

theorem b011_336_348 : Done 3 34 [⟨551,562,35,0⟩,⟨562,573,34,0⟩,⟨573,584,33,0⟩,⟨584,597,32,0⟩,⟨597,609,31,0⟩,⟨609,623,30,0⟩,⟨623,637,29,0⟩,⟨637,652,28,0⟩,⟨652,668,27,0⟩,⟨668,685,26,0⟩,⟨685,703,25,0⟩,⟨703,723,24,0⟩] :=
  join b011_336_342 b011_342_348

theorem b011_325_348 : Done 3 34 [⟨461,468,46,0⟩,⟨468,475,45,0⟩,⟨475,482,44,0⟩,⟨482,490,43,0⟩,⟨490,497,42,0⟩,⟨497,505,41,0⟩,⟨505,514,40,0⟩,⟨514,523,39,0⟩,⟨523,532,38,0⟩,⟨532,541,37,0⟩,⟨541,551,36,0⟩,⟨551,562,35,0⟩,⟨562,573,34,0⟩,⟨573,584,33,0⟩,⟨584,597,32,0⟩,⟨597,609,31,0⟩,⟨609,623,30,0⟩,⟨623,637,29,0⟩,⟨637,652,28,0⟩,⟨652,668,27,0⟩,⟨668,685,26,0⟩,⟨685,703,25,0⟩,⟨703,723,24,0⟩] :=
  join b011_325_336 b011_336_348

theorem b011_348_349 : Done 3 34 [⟨723,743,23,0⟩] :=
  one (R := 23) r011_1086

theorem b011_349_350 : Done 3 34 [⟨743,765,22,0⟩] :=
  one (R := 22) r011_1087

theorem b011_350_351 : Done 3 34 [⟨765,790,21,0⟩] :=
  one (R := 21) r011_1088

theorem b011_349_351 : Done 3 34 [⟨743,765,22,0⟩,⟨765,790,21,0⟩] :=
  join b011_349_350 b011_350_351

theorem b011_348_351 : Done 3 34 [⟨723,743,23,0⟩,⟨743,765,22,0⟩,⟨765,790,21,0⟩] :=
  join b011_348_349 b011_349_351

theorem b011_351_352 : Done 3 34 [⟨790,816,20,0⟩] :=
  one (R := 20) r011_1089

theorem b011_352_353 : Done 3 34 [⟨816,844,19,0⟩] :=
  one (R := 19) r011_1090

theorem b011_353_354 : Done 3 34 [⟨844,875,18,0⟩] :=
  one (R := 18) r011_1091

theorem b011_352_354 : Done 3 34 [⟨816,844,19,0⟩,⟨844,875,18,0⟩] :=
  join b011_352_353 b011_353_354

theorem b011_351_354 : Done 3 34 [⟨790,816,20,0⟩,⟨816,844,19,0⟩,⟨844,875,18,0⟩] :=
  join b011_351_352 b011_352_354

theorem b011_348_354 : Done 3 34 [⟨723,743,23,0⟩,⟨743,765,22,0⟩,⟨765,790,21,0⟩,⟨790,816,20,0⟩,⟨816,844,19,0⟩,⟨844,875,18,0⟩] :=
  join b011_348_351 b011_351_354

theorem b011_354_355 : Done 3 34 [⟨875,909,17,0⟩] :=
  one (R := 17) r011_1092

theorem b011_355_356 : Done 3 34 [⟨909,947,16,0⟩] :=
  one (R := 16) r011_1093

theorem b011_356_357 : Done 3 34 [⟨947,988,15,0⟩] :=
  one (R := 15) r011_1094

theorem b011_355_357 : Done 3 34 [⟨909,947,16,0⟩,⟨947,988,15,0⟩] :=
  join b011_355_356 b011_356_357

theorem b011_354_357 : Done 3 34 [⟨875,909,17,0⟩,⟨909,947,16,0⟩,⟨947,988,15,0⟩] :=
  join b011_354_355 b011_355_357

theorem b011_357_358 : Done 3 34 [⟨988,1035,14,0⟩] :=
  one (R := 14) r011_1095

theorem b011_358_359 : Done 3 34 [⟨1035,1087,13,0⟩] :=
  one (R := 13) r011_1096

theorem b011_359_360 : Done 3 34 [⟨1087,1147,12,0⟩] :=
  one (R := 12) r011_1097

theorem b011_358_360 : Done 3 34 [⟨1035,1087,13,0⟩,⟨1087,1147,12,0⟩] :=
  join b011_358_359 b011_359_360

theorem b011_357_360 : Done 3 34 [⟨988,1035,14,0⟩,⟨1035,1087,13,0⟩,⟨1087,1147,12,0⟩] :=
  join b011_357_358 b011_358_360

theorem b011_354_360 : Done 3 34 [⟨875,909,17,0⟩,⟨909,947,16,0⟩,⟨947,988,15,0⟩,⟨988,1035,14,0⟩,⟨1035,1087,13,0⟩,⟨1087,1147,12,0⟩] :=
  join b011_354_357 b011_357_360

theorem b011_348_360 : Done 3 34 [⟨723,743,23,0⟩,⟨743,765,22,0⟩,⟨765,790,21,0⟩,⟨790,816,20,0⟩,⟨816,844,19,0⟩,⟨844,875,18,0⟩,⟨875,909,17,0⟩,⟨909,947,16,0⟩,⟨947,988,15,0⟩,⟨988,1035,14,0⟩,⟨1035,1087,13,0⟩,⟨1087,1147,12,0⟩] :=
  join b011_348_354 b011_354_360

theorem b011_360_361 : Done 3 34 [⟨1147,1215,11,0⟩] :=
  one (R := 11) r011_1098

theorem b011_361_362 : Done 3 34 [⟨1215,1295,10,0⟩] :=
  one (R := 10) r011_1099

theorem b011_362_363 : Done 3 34 [⟨1295,1389,9,0⟩] :=
  one (R := 9) r011_1100

theorem b011_361_363 : Done 3 34 [⟨1215,1295,10,0⟩,⟨1295,1389,9,0⟩] :=
  join b011_361_362 b011_362_363

theorem b011_360_363 : Done 3 34 [⟨1147,1215,11,0⟩,⟨1215,1295,10,0⟩,⟨1295,1389,9,0⟩] :=
  join b011_360_361 b011_361_363

theorem b011_363_364 : Done 3 34 [⟨1389,1503,8,0⟩] :=
  one (R := 8) r011_1101

theorem b011_364_365 : Done 3 34 [⟨1503,1643,7,0⟩] :=
  one (R := 7) r011_1102

theorem b011_365_366 : Done 3 34 [⟨1643,1821,6,0⟩] :=
  one (R := 6) r011_1103

theorem b011_364_366 : Done 3 34 [⟨1503,1643,7,0⟩,⟨1643,1821,6,0⟩] :=
  join b011_364_365 b011_365_366

theorem b011_363_366 : Done 3 34 [⟨1389,1503,8,0⟩,⟨1503,1643,7,0⟩,⟨1643,1821,6,0⟩] :=
  join b011_363_364 b011_364_366

theorem b011_360_366 : Done 3 34 [⟨1147,1215,11,0⟩,⟨1215,1295,10,0⟩,⟨1295,1389,9,0⟩,⟨1389,1503,8,0⟩,⟨1503,1643,7,0⟩,⟨1643,1821,6,0⟩] :=
  join b011_360_363 b011_363_366

theorem b011_366_367 : Done 3 34 [⟨1821,2056,5,0⟩] :=
  one (R := 5) r011_1104

theorem b011_367_368 : Done 3 34 [⟨2056,2385,4,0⟩] :=
  one (R := 4) r011_1105

theorem b011_368_369 : Done 3 34 [⟨2385,2890,3,0⟩] :=
  one (R := 3) r011_1106

theorem b011_367_369 : Done 3 34 [⟨2056,2385,4,0⟩,⟨2385,2890,3,0⟩] :=
  join b011_367_368 b011_368_369

theorem b011_366_369 : Done 3 34 [⟨1821,2056,5,0⟩,⟨2056,2385,4,0⟩,⟨2385,2890,3,0⟩] :=
  join b011_366_367 b011_367_369

theorem j011_1482 : Rect 3 34 2890 3787 1 3 :=
  vert r011_1107 r011_1108

theorem b011_369_370 : Done 3 34 [⟨2890,3787,2,0⟩] :=
  one (R := 2) j011_1482

theorem j011_1484 : Rect 3 34 3787 6011 1 2 :=
  vert r011_1109 r011_1110

theorem b011_370_371 : Done 3 34 [⟨3787,6011,1,0⟩] :=
  one (R := 1) j011_1484

theorem b011_371_372 : Done 3 34 [⟨6011,10923,0,0⟩] :=
  one (R := 0) (show Rect 3 34 6011 10923 1 1 from fun _ _ _ _ h k => (Nat.not_lt_of_ge h k).elim)

theorem b011_370_372 : Done 3 34 [⟨3787,6011,1,0⟩,⟨6011,10923,0,0⟩] :=
  join b011_370_371 b011_371_372

theorem b011_369_372 : Done 3 34 [⟨2890,3787,2,0⟩,⟨3787,6011,1,0⟩,⟨6011,10923,0,0⟩] :=
  join b011_369_370 b011_370_372

theorem b011_366_372 : Done 3 34 [⟨1821,2056,5,0⟩,⟨2056,2385,4,0⟩,⟨2385,2890,3,0⟩,⟨2890,3787,2,0⟩,⟨3787,6011,1,0⟩,⟨6011,10923,0,0⟩] :=
  join b011_366_369 b011_369_372

theorem b011_360_372 : Done 3 34 [⟨1147,1215,11,0⟩,⟨1215,1295,10,0⟩,⟨1295,1389,9,0⟩,⟨1389,1503,8,0⟩,⟨1503,1643,7,0⟩,⟨1643,1821,6,0⟩,⟨1821,2056,5,0⟩,⟨2056,2385,4,0⟩,⟨2385,2890,3,0⟩,⟨2890,3787,2,0⟩,⟨3787,6011,1,0⟩,⟨6011,10923,0,0⟩] :=
  join b011_360_366 b011_366_372

theorem b011_348_372 : Done 3 34 [⟨723,743,23,0⟩,⟨743,765,22,0⟩,⟨765,790,21,0⟩,⟨790,816,20,0⟩,⟨816,844,19,0⟩,⟨844,875,18,0⟩,⟨875,909,17,0⟩,⟨909,947,16,0⟩,⟨947,988,15,0⟩,⟨988,1035,14,0⟩,⟨1035,1087,13,0⟩,⟨1087,1147,12,0⟩,⟨1147,1215,11,0⟩,⟨1215,1295,10,0⟩,⟨1295,1389,9,0⟩,⟨1389,1503,8,0⟩,⟨1503,1643,7,0⟩,⟨1643,1821,6,0⟩,⟨1821,2056,5,0⟩,⟨2056,2385,4,0⟩,⟨2385,2890,3,0⟩,⟨2890,3787,2,0⟩,⟨3787,6011,1,0⟩,⟨6011,10923,0,0⟩] :=
  join b011_348_360 b011_360_372

theorem b011_325_372 : Done 3 34 [⟨461,468,46,0⟩,⟨468,475,45,0⟩,⟨475,482,44,0⟩,⟨482,490,43,0⟩,⟨490,497,42,0⟩,⟨497,505,41,0⟩,⟨505,514,40,0⟩,⟨514,523,39,0⟩,⟨523,532,38,0⟩,⟨532,541,37,0⟩,⟨541,551,36,0⟩,⟨551,562,35,0⟩,⟨562,573,34,0⟩,⟨573,584,33,0⟩,⟨584,597,32,0⟩,⟨597,609,31,0⟩,⟨609,623,30,0⟩,⟨623,637,29,0⟩,⟨637,652,28,0⟩,⟨652,668,27,0⟩,⟨668,685,26,0⟩,⟨685,703,25,0⟩,⟨703,723,24,0⟩,⟨723,743,23,0⟩,⟨743,765,22,0⟩,⟨765,790,21,0⟩,⟨790,816,20,0⟩,⟨816,844,19,0⟩,⟨844,875,18,0⟩,⟨875,909,17,0⟩,⟨909,947,16,0⟩,⟨947,988,15,0⟩,⟨988,1035,14,0⟩,⟨1035,1087,13,0⟩,⟨1087,1147,12,0⟩,⟨1147,1215,11,0⟩,⟨1215,1295,10,0⟩,⟨1295,1389,9,0⟩,⟨1389,1503,8,0⟩,⟨1503,1643,7,0⟩,⟨1643,1821,6,0⟩,⟨1821,2056,5,0⟩,⟨2056,2385,4,0⟩,⟨2385,2890,3,0⟩,⟨2890,3787,2,0⟩,⟨3787,6011,1,0⟩,⟨6011,10923,0,0⟩] :=
  join b011_325_348 b011_348_372

theorem b011_279_372 : Done 3 34 [⟨293,295,92,0⟩,⟨295,297,91,0⟩,⟨297,299,90,0⟩,⟨299,301,89,0⟩,⟨301,304,88,0⟩,⟨304,306,87,0⟩,⟨306,309,86,0⟩,⟨309,311,85,0⟩,⟨311,313,84,0⟩,⟨313,316,83,0⟩,⟨316,319,82,0⟩,⟨319,321,81,0⟩,⟨321,324,80,0⟩,⟨324,327,79,0⟩,⟨327,329,78,0⟩,⟨329,332,77,0⟩,⟨332,335,76,0⟩,⟨335,338,75,0⟩,⟨338,341,74,0⟩,⟨341,344,73,0⟩,⟨344,347,72,0⟩,⟨347,351,71,0⟩,⟨351,354,70,0⟩,⟨354,357,69,0⟩,⟨357,361,68,0⟩,⟨361,365,67,0⟩,⟨365,368,66,0⟩,⟨368,372,65,0⟩,⟨372,376,64,0⟩,⟨376,379,63,0⟩,⟨379,384,62,0⟩,⟨384,388,61,0⟩,⟨388,392,60,0⟩,⟨392,397,59,0⟩,⟨397,401,58,0⟩,⟨401,406,57,0⟩,⟨406,411,56,0⟩,⟨411,415,55,0⟩,⟨415,421,54,0⟩,⟨421,426,53,0⟩,⟨426,431,52,0⟩,⟨431,437,51,0⟩,⟨437,443,50,0⟩,⟨443,449,49,0⟩,⟨449,455,48,0⟩,⟨455,461,47,0⟩,⟨461,468,46,0⟩,⟨468,475,45,0⟩,⟨475,482,44,0⟩,⟨482,490,43,0⟩,⟨490,497,42,0⟩,⟨497,505,41,0⟩,⟨505,514,40,0⟩,⟨514,523,39,0⟩,⟨523,532,38,0⟩,⟨532,541,37,0⟩,⟨541,551,36,0⟩,⟨551,562,35,0⟩,⟨562,573,34,0⟩,⟨573,584,33,0⟩,⟨584,597,32,0⟩,⟨597,609,31,0⟩,⟨609,623,30,0⟩,⟨623,637,29,0⟩,⟨637,652,28,0⟩,⟨652,668,27,0⟩,⟨668,685,26,0⟩,⟨685,703,25,0⟩,⟨703,723,24,0⟩,⟨723,743,23,0⟩,⟨743,765,22,0⟩,⟨765,790,21,0⟩,⟨790,816,20,0⟩,⟨816,844,19,0⟩,⟨844,875,18,0⟩,⟨875,909,17,0⟩,⟨909,947,16,0⟩,⟨947,988,15,0⟩,⟨988,1035,14,0⟩,⟨1035,1087,13,0⟩,⟨1087,1147,12,0⟩,⟨1147,1215,11,0⟩,⟨1215,1295,10,0⟩,⟨1295,1389,9,0⟩,⟨1389,1503,8,0⟩,⟨1503,1643,7,0⟩,⟨1643,1821,6,0⟩,⟨1821,2056,5,0⟩,⟨2056,2385,4,0⟩,⟨2385,2890,3,0⟩,⟨2890,3787,2,0⟩,⟨3787,6011,1,0⟩,⟨6011,10923,0,0⟩] :=
  join b011_279_325 b011_325_372

theorem b011_186_372 : Done 3 34 [⟨186,187,242,0⟩,⟨187,188,238,0⟩,⟨188,189,236,0⟩,⟨189,190,233,0⟩,⟨190,191,231,0⟩,⟨191,192,227,0⟩,⟨192,193,225,0⟩,⟨193,194,222,0⟩,⟨194,195,220,0⟩,⟨195,196,217,0⟩,⟨196,197,215,0⟩,⟨197,198,212,0⟩,⟨198,199,210,0⟩,⟨199,200,207,0⟩,⟨200,201,206,0⟩,⟨201,202,203,0⟩,⟨202,203,201,0⟩,⟨203,204,198,0⟩,⟨204,205,197,0⟩,⟨205,206,194,0⟩,⟨206,207,192,0⟩,⟨207,208,190,0⟩,⟨208,209,188,0⟩,⟨209,210,186,0⟩,⟨210,211,184,0⟩,⟨211,212,182,0⟩,⟨212,213,180,0⟩,⟨213,214,178,0⟩,⟨214,215,177,0⟩,⟨215,216,174,0⟩,⟨216,217,173,0⟩,⟨217,218,171,0⟩,⟨218,219,169,0⟩,⟨219,220,167,0⟩,⟨220,221,166,0⟩,⟨221,222,164,0⟩,⟨222,223,163,0⟩,⟨223,224,160,0⟩,⟨224,225,159,0⟩,⟨225,226,157,0⟩,⟨226,227,156,0⟩,⟨227,228,154,0⟩,⟨228,229,153,0⟩,⟨229,230,151,0⟩,⟨230,231,150,0⟩,⟨231,232,148,0⟩,⟨232,233,147,0⟩,⟨233,234,145,0⟩,⟨234,235,144,0⟩,⟨235,236,143,0⟩,⟨236,237,142,0⟩,⟨237,238,140,0⟩,⟨238,239,139,0⟩,⟨239,240,137,0⟩,⟨240,241,136,0⟩,⟨241,242,135,0⟩,⟨242,243,134,0⟩,⟨243,244,132,0⟩,⟨244,245,131,0⟩,⟨245,246,130,0⟩,⟨246,247,129,0⟩,⟨247,249,127,0⟩,⟨249,250,125,0⟩,⟨250,251,124,0⟩,⟨251,252,123,0⟩,⟨252,253,122,0⟩,⟨253,254,121,0⟩,⟨254,255,120,0⟩,⟨255,256,119,0⟩,⟨256,257,118,0⟩,⟨257,259,116,0⟩,⟨259,261,114,0⟩,⟨261,262,113,0⟩,⟨262,263,112,0⟩,⟨263,264,111,0⟩,⟨264,265,110,0⟩,⟨265,266,109,0⟩,⟨266,267,108,0⟩,⟨267,268,107,0⟩,⟨268,269,106,0⟩,⟨269,271,105,0⟩,⟨271,272,104,0⟩,⟨272,273,103,0⟩,⟨273,275,102,0⟩,⟨275,277,101,0⟩,⟨277,279,100,0⟩,⟨279,281,99,0⟩,⟨281,283,98,0⟩,⟨283,285,97,0⟩,⟨285,287,96,0⟩,⟨287,289,95,0⟩,⟨289,291,94,0⟩,⟨291,293,93,0⟩,⟨293,295,92,0⟩,⟨295,297,91,0⟩,⟨297,299,90,0⟩,⟨299,301,89,0⟩,⟨301,304,88,0⟩,⟨304,306,87,0⟩,⟨306,309,86,0⟩,⟨309,311,85,0⟩,⟨311,313,84,0⟩,⟨313,316,83,0⟩,⟨316,319,82,0⟩,⟨319,321,81,0⟩,⟨321,324,80,0⟩,⟨324,327,79,0⟩,⟨327,329,78,0⟩,⟨329,332,77,0⟩,⟨332,335,76,0⟩,⟨335,338,75,0⟩,⟨338,341,74,0⟩,⟨341,344,73,0⟩,⟨344,347,72,0⟩,⟨347,351,71,0⟩,⟨351,354,70,0⟩,⟨354,357,69,0⟩,⟨357,361,68,0⟩,⟨361,365,67,0⟩,⟨365,368,66,0⟩,⟨368,372,65,0⟩,⟨372,376,64,0⟩,⟨376,379,63,0⟩,⟨379,384,62,0⟩,⟨384,388,61,0⟩,⟨388,392,60,0⟩,⟨392,397,59,0⟩,⟨397,401,58,0⟩,⟨401,406,57,0⟩,⟨406,411,56,0⟩,⟨411,415,55,0⟩,⟨415,421,54,0⟩,⟨421,426,53,0⟩,⟨426,431,52,0⟩,⟨431,437,51,0⟩,⟨437,443,50,0⟩,⟨443,449,49,0⟩,⟨449,455,48,0⟩,⟨455,461,47,0⟩,⟨461,468,46,0⟩,⟨468,475,45,0⟩,⟨475,482,44,0⟩,⟨482,490,43,0⟩,⟨490,497,42,0⟩,⟨497,505,41,0⟩,⟨505,514,40,0⟩,⟨514,523,39,0⟩,⟨523,532,38,0⟩,⟨532,541,37,0⟩,⟨541,551,36,0⟩,⟨551,562,35,0⟩,⟨562,573,34,0⟩,⟨573,584,33,0⟩,⟨584,597,32,0⟩,⟨597,609,31,0⟩,⟨609,623,30,0⟩,⟨623,637,29,0⟩,⟨637,652,28,0⟩,⟨652,668,27,0⟩,⟨668,685,26,0⟩,⟨685,703,25,0⟩,⟨703,723,24,0⟩,⟨723,743,23,0⟩,⟨743,765,22,0⟩,⟨765,790,21,0⟩,⟨790,816,20,0⟩,⟨816,844,19,0⟩,⟨844,875,18,0⟩,⟨875,909,17,0⟩,⟨909,947,16,0⟩,⟨947,988,15,0⟩,⟨988,1035,14,0⟩,⟨1035,1087,13,0⟩,⟨1087,1147,12,0⟩,⟨1147,1215,11,0⟩,⟨1215,1295,10,0⟩,⟨1295,1389,9,0⟩,⟨1389,1503,8,0⟩,⟨1503,1643,7,0⟩,⟨1643,1821,6,0⟩,⟨1821,2056,5,0⟩,⟨2056,2385,4,0⟩,⟨2385,2890,3,0⟩,⟨2890,3787,2,0⟩,⟨3787,6011,1,0⟩,⟨6011,10923,0,0⟩] :=
  join b011_186_279 b011_279_372

theorem b011_0_372 : Done 3 34 [⟨0,1,368609688,741455⟩,⟨1,2,9860166,331588⟩,⟨2,3,4624834,280243⟩,⟨3,4,1672758,223557⟩,⟨4,5,1148667,205642⟩,⟨5,6,628140,179829⟩,⟨6,7,489070,170101⟩,⟨7,8,318184,154603⟩,⟨8,9,263755,148290⟩,⟨9,10,188873,137684⟩,⟨10,11,162555,133168⟩,⟨11,12,123712,125328⟩,⟨12,13,109172,121894⟩,⟨13,14,86656,0⟩,⟨14,15,77850,0⟩,⟨15,16,63730,0⟩,⟨16,17,58026,0⟩,⟨17,18,48634,0⟩,⟨18,19,44745,0⟩,⟨19,20,38207,0⟩,⟨20,21,35446,0⟩,⟨21,22,30726,0⟩,⟨22,23,28701,0⟩,⟨23,24,25190,0⟩,⟨24,25,23664,0⟩,⟨25,26,20987,0⟩,⟨26,27,19810,0⟩,⟨27,28,17727,0⟩,⟨28,29,16802,0⟩,⟨29,30,15150,0⟩,⟨30,31,14411,0⟩,⟨31,32,13082,0⟩,⟨32,33,12483,0⟩,⟨33,34,11398,0⟩,⟨34,35,10906,0⟩,⟨35,36,10010,0⟩,⟨36,37,9601,0⟩,⟨37,38,8854,0⟩,⟨38,39,8511,0⟩,⟨39,40,7881,0⟩,⟨40,41,7591,0⟩,⟨41,42,7055,0⟩,⟨42,43,6807,0⟩,⟨43,44,6349,0⟩,⟨44,45,6136,0⟩,⟨45,46,5740,0⟩,⟨46,47,5556,0⟩,⟨47,48,5212,0⟩,⟨48,49,5052,0⟩,⟨49,50,4752,0⟩,⟨50,51,4611,0⟩,⟨51,52,4348,0⟩,⟨52,53,4224,0⟩,⟨53,54,3992,0⟩,⟨54,55,3882,0⟩,⟨55,56,3676,0⟩,⟨56,57,3579,0⟩,⟨57,58,3395,0⟩,⟨58,59,3309,0⟩,⟨59,60,3145,0⟩,⟨60,61,3067,0⟩,⟨61,62,2920,0⟩,⟨62,63,2850,0⟩,⟨63,64,2717,0⟩,⟨64,65,2654,0⟩,⟨65,66,2535,0⟩,⟨66,67,2478,0⟩,⟨67,68,2369,0⟩,⟨68,69,2318,0⟩,⟨69,70,2219,0⟩,⟨70,71,2172,0⟩,⟨71,72,2082,0⟩,⟨72,73,2039,0⟩,⟨73,74,1957,0⟩,⟨74,75,1918,0⟩,⟨75,76,1842,0⟩,⟨76,77,1806,0⟩,⟨77,78,1737,0⟩,⟨78,79,1704,0⟩,⟨79,80,1641,0⟩,⟨80,81,1610,0⟩,⟨81,82,1552,0⟩,⟨82,83,1524,0⟩,⟨83,84,1469,0⟩,⟨84,85,1443,0⟩,⟨85,86,1393,0⟩,⟨86,87,1369,0⟩,⟨87,88,1323,0⟩,⟨88,89,1300,0⟩,⟨89,90,1257,0⟩,⟨90,91,1237,0⟩,⟨91,92,1196,0⟩,⟨92,93,1177,0⟩,⟨93,94,1140,0⟩,⟨94,95,1122,0⟩,⟨95,96,1087,0⟩,⟨96,97,1070,0⟩,⟨97,98,1037,0⟩,⟨98,99,1022,0⟩,⟨99,100,991,0⟩,⟨100,101,976,0⟩,⟨101,102,948,0⟩,⟨102,103,934,0⟩,⟨103,104,907,0⟩,⟨104,105,894,0⟩,⟨105,106,869,0⟩,⟨106,107,857,0⟩,⟨107,108,833,0⟩,⟨108,109,821,0⟩,⟨109,110,799,0⟩,⟨110,111,788,0⟩,⟨111,112,767,0⟩,⟨112,113,757,0⟩,⟨113,114,737,0⟩,⟨114,115,728,0⟩,⟨115,116,709,0⟩,⟨116,117,700,0⟩,⟨117,118,682,0⟩,⟨118,119,673,0⟩,⟨119,120,657,0⟩,⟨120,121,648,0⟩,⟨121,122,633,0⟩,⟨122,123,625,0⟩,⟨123,124,610,0⟩,⟨124,125,602,0⟩,⟨125,126,588,0⟩,⟨126,127,581,0⟩,⟨127,128,568,0⟩,⟨128,129,561,0⟩,⟨129,130,548,0⟩,⟨130,131,542,0⟩,⟨131,132,529,0⟩,⟨132,133,523,0⟩,⟨133,134,512,0⟩,⟨134,135,506,0⟩,⟨135,136,495,0⟩,⟨136,137,489,0⟩,⟨137,138,479,0⟩,⟨138,139,474,0⟩,⟨139,140,464,0⟩,⟨140,141,459,0⟩,⟨141,142,449,0⟩,⟨142,143,444,0⟩,⟨143,144,435,0⟩,⟨144,145,430,0⟩,⟨145,146,422,0⟩,⟨146,147,417,0⟩,⟨147,148,409,0⟩,⟨148,149,405,0⟩,⟨149,150,397,0⟩,⟨150,151,393,0⟩,⟨151,152,385,0⟩,⟨152,153,381,0⟩,⟨153,154,374,0⟩,⟨154,155,370,0⟩,⟨155,156,363,0⟩,⟨156,157,360,0⟩,⟨157,158,353,0⟩,⟨158,159,349,0⟩,⟨159,160,343,0⟩,⟨160,161,340,0⟩,⟨161,162,333,0⟩,⟨162,163,330,0⟩,⟨163,164,324,0⟩,⟨164,165,321,0⟩,⟨165,166,316,0⟩,⟨166,167,313,0⟩,⟨167,168,307,0⟩,⟨168,169,304,0⟩,⟨169,170,299,0⟩,⟨170,171,296,0⟩,⟨171,172,291,0⟩,⟨172,173,289,0⟩,⟨173,174,284,0⟩,⟨174,175,281,0⟩,⟨175,176,277,0⟩,⟨176,177,274,0⟩,⟨177,178,270,0⟩,⟨178,179,267,0⟩,⟨179,180,263,0⟩,⟨180,181,261,0⟩,⟨181,182,256,0⟩,⟨182,183,254,0⟩,⟨183,184,250,0⟩,⟨184,185,248,0⟩,⟨185,186,244,0⟩,⟨186,187,242,0⟩,⟨187,188,238,0⟩,⟨188,189,236,0⟩,⟨189,190,233,0⟩,⟨190,191,231,0⟩,⟨191,192,227,0⟩,⟨192,193,225,0⟩,⟨193,194,222,0⟩,⟨194,195,220,0⟩,⟨195,196,217,0⟩,⟨196,197,215,0⟩,⟨197,198,212,0⟩,⟨198,199,210,0⟩,⟨199,200,207,0⟩,⟨200,201,206,0⟩,⟨201,202,203,0⟩,⟨202,203,201,0⟩,⟨203,204,198,0⟩,⟨204,205,197,0⟩,⟨205,206,194,0⟩,⟨206,207,192,0⟩,⟨207,208,190,0⟩,⟨208,209,188,0⟩,⟨209,210,186,0⟩,⟨210,211,184,0⟩,⟨211,212,182,0⟩,⟨212,213,180,0⟩,⟨213,214,178,0⟩,⟨214,215,177,0⟩,⟨215,216,174,0⟩,⟨216,217,173,0⟩,⟨217,218,171,0⟩,⟨218,219,169,0⟩,⟨219,220,167,0⟩,⟨220,221,166,0⟩,⟨221,222,164,0⟩,⟨222,223,163,0⟩,⟨223,224,160,0⟩,⟨224,225,159,0⟩,⟨225,226,157,0⟩,⟨226,227,156,0⟩,⟨227,228,154,0⟩,⟨228,229,153,0⟩,⟨229,230,151,0⟩,⟨230,231,150,0⟩,⟨231,232,148,0⟩,⟨232,233,147,0⟩,⟨233,234,145,0⟩,⟨234,235,144,0⟩,⟨235,236,143,0⟩,⟨236,237,142,0⟩,⟨237,238,140,0⟩,⟨238,239,139,0⟩,⟨239,240,137,0⟩,⟨240,241,136,0⟩,⟨241,242,135,0⟩,⟨242,243,134,0⟩,⟨243,244,132,0⟩,⟨244,245,131,0⟩,⟨245,246,130,0⟩,⟨246,247,129,0⟩,⟨247,249,127,0⟩,⟨249,250,125,0⟩,⟨250,251,124,0⟩,⟨251,252,123,0⟩,⟨252,253,122,0⟩,⟨253,254,121,0⟩,⟨254,255,120,0⟩,⟨255,256,119,0⟩,⟨256,257,118,0⟩,⟨257,259,116,0⟩,⟨259,261,114,0⟩,⟨261,262,113,0⟩,⟨262,263,112,0⟩,⟨263,264,111,0⟩,⟨264,265,110,0⟩,⟨265,266,109,0⟩,⟨266,267,108,0⟩,⟨267,268,107,0⟩,⟨268,269,106,0⟩,⟨269,271,105,0⟩,⟨271,272,104,0⟩,⟨272,273,103,0⟩,⟨273,275,102,0⟩,⟨275,277,101,0⟩,⟨277,279,100,0⟩,⟨279,281,99,0⟩,⟨281,283,98,0⟩,⟨283,285,97,0⟩,⟨285,287,96,0⟩,⟨287,289,95,0⟩,⟨289,291,94,0⟩,⟨291,293,93,0⟩,⟨293,295,92,0⟩,⟨295,297,91,0⟩,⟨297,299,90,0⟩,⟨299,301,89,0⟩,⟨301,304,88,0⟩,⟨304,306,87,0⟩,⟨306,309,86,0⟩,⟨309,311,85,0⟩,⟨311,313,84,0⟩,⟨313,316,83,0⟩,⟨316,319,82,0⟩,⟨319,321,81,0⟩,⟨321,324,80,0⟩,⟨324,327,79,0⟩,⟨327,329,78,0⟩,⟨329,332,77,0⟩,⟨332,335,76,0⟩,⟨335,338,75,0⟩,⟨338,341,74,0⟩,⟨341,344,73,0⟩,⟨344,347,72,0⟩,⟨347,351,71,0⟩,⟨351,354,70,0⟩,⟨354,357,69,0⟩,⟨357,361,68,0⟩,⟨361,365,67,0⟩,⟨365,368,66,0⟩,⟨368,372,65,0⟩,⟨372,376,64,0⟩,⟨376,379,63,0⟩,⟨379,384,62,0⟩,⟨384,388,61,0⟩,⟨388,392,60,0⟩,⟨392,397,59,0⟩,⟨397,401,58,0⟩,⟨401,406,57,0⟩,⟨406,411,56,0⟩,⟨411,415,55,0⟩,⟨415,421,54,0⟩,⟨421,426,53,0⟩,⟨426,431,52,0⟩,⟨431,437,51,0⟩,⟨437,443,50,0⟩,⟨443,449,49,0⟩,⟨449,455,48,0⟩,⟨455,461,47,0⟩,⟨461,468,46,0⟩,⟨468,475,45,0⟩,⟨475,482,44,0⟩,⟨482,490,43,0⟩,⟨490,497,42,0⟩,⟨497,505,41,0⟩,⟨505,514,40,0⟩,⟨514,523,39,0⟩,⟨523,532,38,0⟩,⟨532,541,37,0⟩,⟨541,551,36,0⟩,⟨551,562,35,0⟩,⟨562,573,34,0⟩,⟨573,584,33,0⟩,⟨584,597,32,0⟩,⟨597,609,31,0⟩,⟨609,623,30,0⟩,⟨623,637,29,0⟩,⟨637,652,28,0⟩,⟨652,668,27,0⟩,⟨668,685,26,0⟩,⟨685,703,25,0⟩,⟨703,723,24,0⟩,⟨723,743,23,0⟩,⟨743,765,22,0⟩,⟨765,790,21,0⟩,⟨790,816,20,0⟩,⟨816,844,19,0⟩,⟨844,875,18,0⟩,⟨875,909,17,0⟩,⟨909,947,16,0⟩,⟨947,988,15,0⟩,⟨988,1035,14,0⟩,⟨1035,1087,13,0⟩,⟨1087,1147,12,0⟩,⟨1147,1215,11,0⟩,⟨1215,1295,10,0⟩,⟨1295,1389,9,0⟩,⟨1389,1503,8,0⟩,⟨1503,1643,7,0⟩,⟨1643,1821,6,0⟩,⟨1821,2056,5,0⟩,⟨2056,2385,4,0⟩,⟨2385,2890,3,0⟩,⟨2890,3787,2,0⟩,⟨3787,6011,1,0⟩,⟨6011,10923,0,0⟩] :=
  join b011_0_186 b011_186_372

theorem done011 : Done plan011.c plan011.mask plan011.tiles :=
  b011_0_372

end Erdos137.Direct
#print axioms Erdos137.Direct.done011
