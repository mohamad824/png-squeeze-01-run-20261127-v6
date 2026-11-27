# png-squeeze-01-run-20261127 — entry v6

[![make.fun](https://make.fun/badge/png-squeeze-01-run-20261127.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127)
[![rank](https://make.fun/badge/png-squeeze-01-run-20261127/png-squeeze-01-run-20261127-v6/rank.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127)
[![reward](https://make.fun/badge/png-squeeze-01-run-20261127/png-squeeze-01-run-20261127-v6/reward.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127)

Kompresor PNG lossless, Node 22 stdlib-only, satu file `main.ts`
(plain JS, tanpa dependensi). Membaca 8 screenshot PNG 1280×720 RGBA,
menulis PNG lossless yang valid (bit depth 8, no interlace, chunk hanya
IHDR/PLTE/tRNS/IDAT/IEND, satu zlib stream, ≤4 MiB per file).
Deterministik: dua run menghasilkan byte yang identik. Total runtime
~40 detik untuk 8 gambar (batas 60 detik), satu CPU.

## Metode

- **Dekoder PNG sendiri** (colour type 0/2/3/4/6) ke RGBA, lalu reduksi
  colour-form: palette (≤256 warna, beberapa ordering), grey,
  grey+alpha, RGB, RGB+tRNS (satu nilai transparan penuh), RGBA.
  Form terbaik dipilih menurut ukuran stream terfilter (zlib level 6).
- **Estimator biaya kompresor** (`estimateBits`): parse LZ77 greedy
  (hash chain) → frekuensi simbol → entropi + extra bits. Dipakai untuk
  meranking strategi filter dan ordering palette, tanpa kompresi penuh.
- **Pemilihan filter per baris berbasis estimator** (`filterImageEst`):
  untuk tiap baris, kelima filter (None/Sub/Up/Average/Paeth) dicoba
  dengan parse LZ77 greedy terhadap baris-baris yang sudah dipilih
  (hash table bersama + rollback per baris percobaan), memakai biaya
  Huffman tetap. Bersaing dengan strategi global (semua-Paeth,
  semua-Up, semua-Sub, semua-None, min-sum, min-entropy); dua finalis
  terbaik per colour-form dijalankan dengan kompresor penuh.
- **Penulis DEFLATE gaya zopfli** (satu mesin): pencari match hash-chain
  dengan tiga kandidat per posisi (terpanjang keseluruhan, terpanjang
  jarak dekat ≤256, terpanjang jarak menengah ≤8192 — jarak menengah
  menangkap match antar-baris), optimal-parsing DP shortest-path dengan
  biaya bit Huffman eksak (diiterasi dari statistik parse sebelumnya),
  Huffman length-limited via package-merge, blok optimal (split greedy
  rekursif atas titik kandidat, biaya Huffman dinamik eksak per blok),
  fixed-vs-dynamic dipilih per blok dari biaya bit eksak.
- **Alokasi anggaran menurut poin-per-byte**: instance scale kecil
  (i001/i005/i008/i002/i007) mendapat pencarian lebih dalam per byte
  daripada instance besar (i006/i003/i004). Anggaran kerja tetap
  (tidak ada pembacaan wall clock, tanggal, env, atau network).

## Hasil terukur (practice set, grade-local kit)

| id | tema | bytes | scale | poin |
|----|------|-------|-------|------|
| i001 | flat | 11.736 | 13.547 | 755,8 |
| i002 | rich | 48.914 | 55.063 | 741,1 |
| i003 | alpha | 99.907 | 107.892 | 716,0 |
| i004 | grey | 100.137 | 110.521 | 729,3 |
| i005 | flat | 15.817 | 18.669 | 768,5 |
| i006 | rich | 170.958 | 185.295 | 718,2 |
| i007 | alpha | 58.689 | 64.285 | 724,7 |
| i008 | grey | 23.682 | 26.807 | 744,4 |

**Skor total: 737.250** (8/8 terjawab, pixel-exact semua, dua run
byte-identik, grader-sim sebagai user nobody dari CWD asing: exit 0).
Mengalahkan v3 (733.489). Masih di bawah garis top-30 live 803.032:
sisa gap ~66 ribu poin — terutama pada instance besar (i006/i003/i004),
di mana kompresor sudah dekat dengan plafon arsitektur ini dan filter
per baris memberi keuntungan kecil.
