import KCover
import KBPart144
import KBPart145
import KBPart146

namespace Whole.Grid.K
set_option maxHeartbeats 0
set_option maxRecDepth 40000
theorem g144 : Covers 5929 5941 [v5929,v5932,v5935,v5938] :=
  (Covers.push (LogRows.cons p5929 (LogRows.cons p5930 (LogRows.cons p5931 LogRows.nil))) b5929 (by decide)
    (Covers.push (LogRows.cons p5932 (LogRows.cons p5933 (LogRows.cons p5934 LogRows.nil))) b5932 (by decide)
    (Covers.push (LogRows.cons p5935 (LogRows.cons p5936 (LogRows.cons p5937 LogRows.nil))) b5935 (by decide)
    (Covers.push (LogRows.cons p5938 (LogRows.cons p5939 (LogRows.cons p5940 LogRows.nil))) b5938 (by decide)
    Covers.empty))))

theorem g145 : Covers 5941 5953 [v5941,v5944,v5947,v5950] :=
  (Covers.push (LogRows.cons p5941 (LogRows.cons p5942 (LogRows.cons p5943 LogRows.nil))) b5941 (by decide)
    (Covers.push (LogRows.cons p5944 (LogRows.cons p5945 (LogRows.cons p5946 LogRows.nil))) b5944 (by decide)
    (Covers.push (LogRows.cons p5947 (LogRows.cons p5948 (LogRows.cons p5949 LogRows.nil))) b5947 (by decide)
    (Covers.push (LogRows.cons p5950 (LogRows.cons p5951 (LogRows.cons p5952 LogRows.nil))) b5950 (by decide)
    Covers.empty))))

theorem g146 : Covers 5953 5965 [v5953,v5956,v5959,v5962] :=
  (Covers.push (LogRows.cons p5953 (LogRows.cons p5954 (LogRows.cons p5955 LogRows.nil))) b5953 (by decide)
    (Covers.push (LogRows.cons p5956 (LogRows.cons p5957 (LogRows.cons p5958 LogRows.nil))) b5956 (by decide)
    (Covers.push (LogRows.cons p5959 (LogRows.cons p5960 (LogRows.cons p5961 LogRows.nil))) b5959 (by decide)
    (Covers.push (LogRows.cons p5962 (LogRows.cons p5963 (LogRows.cons p5964 LogRows.nil))) b5962 (by decide)
    Covers.empty))))

def data48 : List Nat := [0x1449fd5ad35700000000000000000000056cea11f69cf6dcdbbe566a29,0xa61000000000000000000000000000002bc94c13437f5de27,0x1449fd5ad35700000000000000000000056cea11f69cf6dcdbbe566a29,0xa61000000000000000000000000000002bc94c13437f5de27,0x437a009d777970000000000000000000122757fb3da3a4a32cd9e5c9308,0x22843000000000000000000000000000091bb85d444d7b5926d,0x300000000000000000000000000000000e071df786b84860000000000000000003ce17f07b13f999aed5f30e6256d,0x72c192000000000000000000000000001e53be145bff49e36dc5,0xb10000000000000000000000000000002eab6363b2be2adf00000000000000000cccdd2b2be31c5324e8b05223375e,0x17d8a9440000000000000000000000000650874b0c72a41036f631,0x24cd000000000000000000000000000009b4ec761efd2ad41e0000000000000002b3e19f1f9da427b09fa14c4dd24faa,0x4f49c8d8700000000000000000000000150d55d3758dc84225eedec,0x3f17800000000000000000000000000010a897580cb428c3ce9000000000000004b74e8fa03ac81527ae46db941c51127,0x87f227995a000000000000000000000024338c2167d0ba3175c91af6,0x6c29ff000000000000000000000000001c992c694af80b32eeae0000000000000845ed4bf95374a2bf10c5f493d4bd68fa,0xe91a8b4512d0000000000000000000003e4e9b4a60b28b43c3866101d,0x4abc4f1620000000000000000000000013dc2b2bd1268509e17ba0d000000000063f3d8137874793f48092fb323fd04c4cadd,0x200000000000000000000000000000000a129e0390006160000000000000000002bae7ee646d6cf20941f540251b7,0xaaf693d925bbee,0x26,0x233b5982,0x0]
theorem data48_ok : Covers 5929 5965 [data48] :=
  Covers.reduce (Covers.join g144 (Covers.join g145 g146)) (by decide +kernel)
end Whole.Grid.K
