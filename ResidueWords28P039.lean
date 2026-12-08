import ResidueNames28

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete28

theorem p3_40 : pGoal base e3 e40 :=
  pIndexed_sound base (p:=[v4, v11, v15, v19, v23, v20, v21, v17, v16, v18, v22, v26, v24, v27, v10, v14, v12, v13, v9, v0, v1, v6, v8, v5, v7, v2, v3])
    (q:=[e41, e14, e20, e26, e29, e27, e24, e21, e22, e25, e31, e34, e35, e38, e13, e16, e15, e12, e39, e0, e9, e5, e7, e4, e10, e2]) (by decide)

theorem p3_41 : pGoal base e3 e41 :=
  pIndexed_sound base (p:=[v4, v7, v2, v1, v0, v5, v8, v3, v10, v14, v12, v13, v9, v25, v24, v26, v22, v18, v16, v17, v21, v20, v23, v19, v15, v11])
    (q:=[e6, e10, e1, e0, e8, e7, e11, e40, e13, e16, e15, e12, e36, e33, e34, e31, e25, e22, e21, e24, e27, e29, e26, e20, e14]) (by decide)

theorem p4_5 : pGoal base e4 e5 :=
  pIndexed_sound base (p:=[v5, v8, v3, v10, v14, v18, v16, v17, v21, v25, v24, v27, v23, v20, v22, v26, v11, v15, v12, v13, v9, v0, v1, v2, v7, v4, v6])
    (q:=[e7, e11, e40, e13, e19, e22, e21, e24, e30, e33, e35, e32, e29, e28, e31, e37, e14, e17, e15, e12, e39, e0, e1, e10, e6, e3]) (by decide)

theorem p4_6 : pGoal base e4 e6 :=
  pIndexed_sound base (p:=[v5, v0, v1, v6, v4, v11, v15, v19, v23, v20, v21, v17, v16, v18, v22, v26, v24, v25, v9, v13, v12, v14, v10, v3, v2, v7])
    (q:=[e8, e0, e9, e3, e41, e14, e20, e26, e29, e27, e24, e21, e22, e25, e31, e34, e33, e36, e12, e15, e16, e13, e40, e2, e10]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete28
