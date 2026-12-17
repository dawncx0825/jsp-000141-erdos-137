import Erdos137.AnchorRows00
import Erdos137.AnchorRows01
import Erdos137.AnchorRows02
import Erdos137.AnchorRows03
import Erdos137.AnchorRows04
import Erdos137.AnchorRows05
import Erdos137.AnchorRows06
import Erdos137.AnchorRows07
import Erdos137.AnchorRows08
import Erdos137.AnchorRows09
import Erdos137.AnchorRows10
import Erdos137.AnchorRows11
import Erdos137.AnchorRows12
import Erdos137.AnchorRows13
import Erdos137.AnchorRows14
import Erdos137.AnchorRows15
import Erdos137.AnchorRows16
import Erdos137.AnchorRows17
namespace Erdos137.Anchor
theorem g257 : GridBox 64 128 128 192 :=
  partsB g255 g256

theorem g260 : GridBox 64 128 192 256 :=
  partsB g258 g259

theorem g261 : GridBox 64 128 128 256 :=
  partsC g257 g260

theorem g262 : GridBox 0 128 128 256 :=
  partsB g254 g261

theorem g265 : GridBox 128 192 128 192 :=
  partsC g263 g264

theorem g268 : GridBox 192 256 128 192 :=
  partsC g266 g267

theorem g269 : GridBox 128 256 128 192 :=
  partsB g265 g268

theorem g272 : GridBox 128 192 192 256 :=
  partsC g270 g271

theorem g274 : GridBox 128 256 192 256 :=
  partsB g272 g273

theorem g275 : GridBox 128 256 128 256 :=
  partsC g269 g274

theorem g276 : GridBox 0 256 128 256 :=
  partsB g262 g275

theorem g279 : GridBox 256 384 128 160 :=
  partsB g277 g278

theorem g281 : GridBox 256 384 128 192 :=
  partsC g279 g280

theorem g283 : GridBox 256 512 128 192 :=
  partsB g281 g282

theorem g285 : GridBox 256 512 128 256 :=
  partsC g283 g284

theorem g286 : GridBox 0 512 128 256 :=
  partsB g276 g285

theorem g288 : GridBox 0 1024 128 256 :=
  partsB g286 g287

theorem g290 : GridBox 0 2048 128 256 :=
  partsB g288 g289

theorem g292 : GridBox 0 4096 128 256 :=
  partsB g290 g291

theorem g293 : GridBox 0 4096 0 256 :=
  partsC g247 g292

theorem g296 : GridBox 4096 8192 0 1 :=
  partsB g294 g295

theorem g299 : GridBox 4096 8192 1 2 :=
  partsB g297 g298

theorem g300 : GridBox 4096 8192 0 2 :=
  partsC g296 g299

theorem g303 : GridBox 4096 6144 2 4 :=
  partsC g301 g302

theorem g306 : GridBox 6144 8192 2 4 :=
  partsC g304 g305

theorem g307 : GridBox 4096 8192 2 4 :=
  partsB g303 g306

theorem g308 : GridBox 4096 8192 0 4 :=
  partsC g300 g307

theorem g311 : GridBox 4096 6144 4 6 :=
  partsB g309 g310

theorem g314 : GridBox 6144 8192 4 6 :=
  partsC g312 g313

theorem g315 : GridBox 4096 8192 4 6 :=
  partsB g311 g314

theorem g318 : GridBox 4096 6144 6 8 :=
  partsC g316 g317

theorem g321 : GridBox 6144 8192 6 8 :=
  partsC g319 g320

theorem g322 : GridBox 4096 8192 6 8 :=
  partsB g318 g321

theorem g323 : GridBox 4096 8192 4 8 :=
  partsC g315 g322

theorem g324 : GridBox 4096 8192 0 8 :=
  partsC g308 g323

theorem g327 : GridBox 4096 6144 8 10 :=
  partsC g325 g326

theorem g330 : GridBox 6144 8192 8 10 :=
  partsC g328 g329

theorem g331 : GridBox 4096 8192 8 10 :=
  partsB g327 g330

theorem g334 : GridBox 4096 6144 10 12 :=
  partsB g332 g333

theorem g337 : GridBox 6144 8192 10 12 :=
  partsB g335 g336

theorem g338 : GridBox 4096 8192 10 12 :=
  partsB g334 g337

theorem g339 : GridBox 4096 8192 8 12 :=
  partsC g331 g338

theorem g342 : GridBox 4096 5120 12 16 :=
  partsC g340 g341

theorem g345 : GridBox 5120 6144 12 16 :=
  partsC g343 g344

theorem g346 : GridBox 4096 6144 12 16 :=
  partsB g342 g345

theorem g349 : GridBox 6144 8192 12 14 :=
  partsB g347 g348

theorem g352 : GridBox 6144 8192 14 16 :=
  partsC g350 g351

theorem g353 : GridBox 6144 8192 12 16 :=
  partsC g349 g352

theorem g354 : GridBox 4096 8192 12 16 :=
  partsB g346 g353

theorem g355 : GridBox 4096 8192 8 16 :=
  partsC g339 g354

theorem g356 : GridBox 4096 8192 0 16 :=
  partsC g324 g355

theorem g359 : GridBox 4096 6144 16 18 :=
  partsB g357 g358

theorem g362 : GridBox 4096 6144 18 20 :=
  partsB g360 g361

theorem g363 : GridBox 4096 6144 16 20 :=
  partsC g359 g362

theorem g366 : GridBox 4096 5120 20 24 :=
  partsB g364 g365

theorem g368 : GridBox 4096 6144 20 24 :=
  partsB g366 g367

theorem g369 : GridBox 4096 6144 16 24 :=
  partsC g363 g368

theorem g372 : GridBox 6144 8192 16 18 :=
  partsB g370 g371

theorem g374 : GridBox 6144 8192 16 20 :=
  partsC g372 g373

theorem g376 : GridBox 6144 8192 16 24 :=
  partsC g374 g375

theorem g377 : GridBox 4096 8192 16 24 :=
  partsB g369 g376

theorem g379 : GridBox 4096 8192 16 32 :=
  partsC g377 g378

theorem g380 : GridBox 4096 8192 0 32 :=
  partsC g356 g379

theorem g382 : GridBox 4096 8192 0 64 :=
  partsC g380 g381

theorem g384 : GridBox 4096 8192 0 128 :=
  partsC g382 g383

theorem g386 : GridBox 4096 8192 0 256 :=
  partsC g384 g385

theorem g387 : GridBox 0 8192 0 256 :=
  partsB g293 g386

theorem g390 : GridBox 0 16 256 512 :=
  partsB g388 g389

theorem g393 : GridBox 16 32 256 512 :=
  partsC g391 g392

theorem g394 : GridBox 0 32 256 512 :=
  partsB g390 g393

theorem g397 : GridBox 32 64 256 384 :=
  partsB g395 g396

theorem g400 : GridBox 32 64 384 512 :=
  partsB g398 g399

theorem g401 : GridBox 32 64 256 512 :=
  partsC g397 g400

theorem g402 : GridBox 0 64 256 512 :=
  partsB g394 g401

theorem g405 : GridBox 64 96 256 384 :=
  partsC g403 g404

theorem g408 : GridBox 96 128 256 384 :=
  partsC g406 g407

theorem g409 : GridBox 64 128 256 384 :=
  partsB g405 g408

theorem g411 : GridBox 64 128 256 512 :=
  partsC g409 g410

theorem g412 : GridBox 0 128 256 512 :=
  partsB g402 g411

theorem g414 : GridBox 0 256 256 512 :=
  partsB g412 g413

theorem g416 : GridBox 0 512 256 512 :=
  partsB g414 g415

theorem g418 : GridBox 0 1024 256 512 :=
  partsB g416 g417

theorem g420 : GridBox 0 2048 256 512 :=
  partsB g418 g419

theorem g422 : GridBox 0 4096 256 512 :=
  partsB g420 g421

theorem g424 : GridBox 0 8192 256 512 :=
  partsB g422 g423

theorem g425 : GridBox 0 8192 0 512 :=
  partsC g387 g424

theorem g428 : GridBox 8192 12288 0 1 :=
  partsB g426 g427

theorem g431 : GridBox 12288 16384 0 1 :=
  partsB g429 g430

theorem g432 : GridBox 8192 16384 0 1 :=
  partsB g428 g431

theorem g435 : GridBox 8192 12288 1 2 :=
  partsB g433 g434

theorem g438 : GridBox 12288 16384 1 2 :=
  partsB g436 g437

theorem g439 : GridBox 8192 16384 1 2 :=
  partsB g435 g438

theorem g440 : GridBox 8192 16384 0 2 :=
  partsC g432 g439

theorem g443 : GridBox 8192 12288 2 3 :=
  partsB g441 g442

theorem g446 : GridBox 8192 12288 3 4 :=
  partsB g444 g445

theorem g447 : GridBox 8192 12288 2 4 :=
  partsC g443 g446

theorem g450 : GridBox 12288 16384 2 3 :=
  partsB g448 g449

theorem g453 : GridBox 12288 16384 3 4 :=
  partsB g451 g452

theorem g454 : GridBox 12288 16384 2 4 :=
  partsC g450 g453

theorem g455 : GridBox 8192 16384 2 4 :=
  partsB g447 g454

theorem g456 : GridBox 8192 16384 0 4 :=
  partsC g440 g455

theorem g459 : GridBox 8192 10240 4 6 :=
  partsC g457 g458

theorem g462 : GridBox 10240 12288 4 6 :=
  partsC g460 g461

theorem g463 : GridBox 8192 12288 4 6 :=
  partsB g459 g462

theorem g466 : GridBox 12288 16384 4 5 :=
  partsB g464 g465

theorem g469 : GridBox 12288 16384 5 6 :=
  partsB g467 g468

theorem g470 : GridBox 12288 16384 4 6 :=
  partsC g466 g469

theorem g471 : GridBox 8192 16384 4 6 :=
  partsB g463 g470

theorem g474 : GridBox 8192 12288 6 7 :=
  partsB g472 g473

theorem g477 : GridBox 8192 12288 7 8 :=
  partsB g475 g476

theorem g478 : GridBox 8192 12288 6 8 :=
  partsC g474 g477

theorem g481 : GridBox 12288 16384 6 7 :=
  partsB g479 g480

theorem g484 : GridBox 12288 16384 7 8 :=
  partsB g482 g483

theorem g485 : GridBox 12288 16384 6 8 :=
  partsC g481 g484

theorem g486 : GridBox 8192 16384 6 8 :=
  partsB g478 g485

theorem g487 : GridBox 8192 16384 4 8 :=
  partsC g471 g486

theorem g488 : GridBox 8192 16384 0 8 :=
  partsC g456 g487

theorem g491 : GridBox 8192 12288 8 9 :=
  partsB g489 g490

theorem g494 : GridBox 8192 12288 9 10 :=
  partsB g492 g493

theorem g495 : GridBox 8192 12288 8 10 :=
  partsC g491 g494

theorem g498 : GridBox 12288 16384 8 9 :=
  partsB g496 g497

theorem g501 : GridBox 12288 16384 9 10 :=
  partsB g499 g500

theorem g502 : GridBox 12288 16384 8 10 :=
  partsC g498 g501

theorem g503 : GridBox 8192 16384 8 10 :=
  partsB g495 g502

theorem g506 : GridBox 8192 10240 10 12 :=
  partsB g504 g505

theorem g509 : GridBox 10240 12288 10 12 :=
  partsB g507 g508

theorem g510 : GridBox 8192 12288 10 12 :=
  partsB g506 g509

theorem g512 : GridBox 8192 16384 10 12 :=
  partsB g510 g511

theorem g513 : GridBox 8192 16384 8 12 :=
  partsC g503 g512

theorem g516 : GridBox 8192 10240 12 14 :=
  partsB g514 g515

theorem g519 : GridBox 8192 10240 14 16 :=
  partsC g517 g518

theorem g520 : GridBox 8192 10240 12 16 :=
  partsC g516 g519

theorem g522 : GridBox 8192 12288 12 16 :=
  partsB g520 g521

theorem g524 : GridBox 8192 16384 12 16 :=
  partsB g522 g523

theorem g525 : GridBox 8192 16384 8 16 :=
  partsC g513 g524

theorem g526 : GridBox 8192 16384 0 16 :=
  partsC g488 g525

theorem g528 : GridBox 8192 16384 0 32 :=
  partsC g526 g527

theorem g530 : GridBox 8192 16384 0 64 :=
  partsC g528 g529

theorem g532 : GridBox 8192 16384 0 128 :=
  partsC g530 g531

theorem g534 : GridBox 8192 16384 0 256 :=
  partsC g532 g533

theorem g536 : GridBox 8192 16384 0 512 :=
  partsC g534 g535

theorem g537 : GridBox 0 16384 0 512 :=
  partsB g425 g536

theorem g540 : GridBox 16384 20480 0 1 :=
  partsB g538 g539

theorem g543 : GridBox 20480 24576 0 1 :=
  partsB g541 g542

theorem g544 : GridBox 16384 24576 0 1 :=
  partsB g540 g543

theorem g547 : GridBox 24576 28672 0 1 :=
  partsB g545 g546

theorem g550 : GridBox 28672 32768 0 1 :=
  partsB g548 g549

theorem g551 : GridBox 24576 32768 0 1 :=
  partsB g547 g550

theorem g552 : GridBox 16384 32768 0 1 :=
  partsB g544 g551

theorem g555 : GridBox 16384 20480 1 2 :=
  partsB g553 g554

theorem g558 : GridBox 20480 24576 1 2 :=
  partsB g556 g557

theorem g559 : GridBox 16384 24576 1 2 :=
  partsB g555 g558

theorem g562 : GridBox 24576 28672 1 2 :=
  partsB g560 g561

theorem g565 : GridBox 28672 32768 1 2 :=
  partsB g563 g564

theorem g566 : GridBox 24576 32768 1 2 :=
  partsB g562 g565

theorem g567 : GridBox 16384 32768 1 2 :=
  partsB g559 g566

theorem g568 : GridBox 16384 32768 0 2 :=
  partsC g552 g567

theorem g571 : GridBox 16384 20480 2 3 :=
  partsB g569 g570

theorem g574 : GridBox 20480 24576 2 3 :=
  partsB g572 g573

theorem g575 : GridBox 16384 24576 2 3 :=
  partsB g571 g574

theorem g578 : GridBox 16384 20480 3 4 :=
  partsB g576 g577

theorem g581 : GridBox 20480 24576 3 4 :=
  partsB g579 g580

theorem g582 : GridBox 16384 24576 3 4 :=
  partsB g578 g581

theorem g583 : GridBox 16384 24576 2 4 :=
  partsC g575 g582

theorem g586 : GridBox 24576 28672 2 3 :=
  partsB g584 g585

theorem g589 : GridBox 28672 32768 2 3 :=
  partsB g587 g588

theorem g590 : GridBox 24576 32768 2 3 :=
  partsB g586 g589

theorem g593 : GridBox 24576 28672 3 4 :=
  partsB g591 g592

theorem g596 : GridBox 28672 32768 3 4 :=
  partsB g594 g595

theorem g597 : GridBox 24576 32768 3 4 :=
  partsB g593 g596

theorem g598 : GridBox 24576 32768 2 4 :=
  partsC g590 g597

theorem g599 : GridBox 16384 32768 2 4 :=
  partsB g583 g598

theorem g600 : GridBox 16384 32768 0 4 :=
  partsC g568 g599

theorem g603 : GridBox 16384 20480 4 5 :=
  partsB g601 g602

theorem g606 : GridBox 16384 20480 5 6 :=
  partsB g604 g605

theorem g607 : GridBox 16384 20480 4 6 :=
  partsC g603 g606

theorem g610 : GridBox 20480 24576 4 5 :=
  partsB g608 g609

theorem g613 : GridBox 20480 24576 5 6 :=
  partsB g611 g612

theorem g614 : GridBox 20480 24576 4 6 :=
  partsC g610 g613

theorem g615 : GridBox 16384 24576 4 6 :=
  partsB g607 g614

theorem g618 : GridBox 24576 28672 4 5 :=
  partsB g616 g617

theorem g621 : GridBox 28672 32768 4 5 :=
  partsB g619 g620

theorem g622 : GridBox 24576 32768 4 5 :=
  partsB g618 g621

theorem g625 : GridBox 24576 28672 5 6 :=
  partsB g623 g624

theorem g628 : GridBox 28672 32768 5 6 :=
  partsB g626 g627

theorem g629 : GridBox 24576 32768 5 6 :=
  partsB g625 g628

theorem g630 : GridBox 24576 32768 4 6 :=
  partsC g622 g629

theorem g631 : GridBox 16384 32768 4 6 :=
  partsB g615 g630

theorem g634 : GridBox 16384 20480 6 7 :=
  partsB g632 g633

theorem g637 : GridBox 20480 24576 6 7 :=
  partsB g635 g636

theorem g638 : GridBox 16384 24576 6 7 :=
  partsB g634 g637

theorem g641 : GridBox 16384 20480 7 8 :=
  partsB g639 g640

theorem g643 : GridBox 16384 24576 7 8 :=
  partsB g641 g642

theorem g644 : GridBox 16384 24576 6 8 :=
  partsC g638 g643

theorem g647 : GridBox 24576 28672 6 7 :=
  partsB g645 g646

theorem g650 : GridBox 28672 32768 6 7 :=
  partsB g648 g649

theorem g651 : GridBox 24576 32768 6 7 :=
  partsB g647 g650

theorem g653 : GridBox 24576 32768 6 8 :=
  partsC g651 g652

theorem g654 : GridBox 16384 32768 6 8 :=
  partsB g644 g653

theorem g655 : GridBox 16384 32768 4 8 :=
  partsC g631 g654

theorem g656 : GridBox 16384 32768 0 8 :=
  partsC g600 g655

theorem g659 : GridBox 16384 20480 8 9 :=
  partsB g657 g658

theorem g661 : GridBox 16384 24576 8 9 :=
  partsB g659 g660

theorem g663 : GridBox 16384 24576 8 10 :=
  partsC g661 g662

theorem g665 : GridBox 16384 32768 8 10 :=
  partsB g663 g664

theorem g667 : GridBox 16384 32768 8 12 :=
  partsC g665 g666

theorem g669 : GridBox 16384 32768 8 16 :=
  partsC g667 g668

theorem g670 : GridBox 16384 32768 0 16 :=
  partsC g656 g669

theorem g672 : GridBox 16384 32768 0 32 :=
  partsC g670 g671

theorem g674 : GridBox 16384 32768 0 64 :=
  partsC g672 g673

theorem g676 : GridBox 16384 32768 0 128 :=
  partsC g674 g675

theorem g678 : GridBox 16384 32768 0 256 :=
  partsC g676 g677

theorem g680 : GridBox 16384 32768 0 512 :=
  partsC g678 g679

theorem g681 : GridBox 0 32768 0 512 :=
  partsB g537 g680

theorem g684 : GridBox 0 8 512 1024 :=
  partsB g682 g683

theorem g687 : GridBox 8 16 512 1024 :=
  partsC g685 g686

theorem g688 : GridBox 0 16 512 1024 :=
  partsB g684 g687

theorem g691 : GridBox 16 32 512 768 :=
  partsB g689 g690

theorem g694 : GridBox 16 32 768 1024 :=
  partsB g692 g693

theorem g695 : GridBox 16 32 512 1024 :=
  partsC g691 g694

theorem g696 : GridBox 0 32 512 1024 :=
  partsB g688 g695

theorem g699 : GridBox 32 48 512 768 :=
  partsC g697 g698

theorem g701 : GridBox 32 64 512 768 :=
  partsB g699 g700

theorem g703 : GridBox 32 64 512 1024 :=
  partsC g701 g702

theorem g704 : GridBox 0 64 512 1024 :=
  partsB g696 g703

theorem g706 : GridBox 0 128 512 1024 :=
  partsB g704 g705

theorem g708 : GridBox 0 256 512 1024 :=
  partsB g706 g707

theorem g710 : GridBox 0 512 512 1024 :=
  partsB g708 g709

theorem g712 : GridBox 0 1024 512 1024 :=
  partsB g710 g711

theorem g714 : GridBox 0 2048 512 1024 :=
  partsB g712 g713

theorem g716 : GridBox 0 4096 512 1024 :=
  partsB g714 g715

theorem g718 : GridBox 0 8192 512 1024 :=
  partsB g716 g717

theorem g720 : GridBox 0 16384 512 1024 :=
  partsB g718 g719

theorem g722 : GridBox 0 32768 512 1024 :=
  partsB g720 g721

theorem g723 : GridBox 0 32768 0 1024 :=
  partsC g681 g722

theorem g726 : GridBox 32768 36864 0 1 :=
  partsB g724 g725

theorem g729 : GridBox 36864 40960 0 1 :=
  partsB g727 g728

theorem g730 : GridBox 32768 40960 0 1 :=
  partsB g726 g729

theorem g733 : GridBox 40960 45056 0 1 :=
  partsB g731 g732

theorem g736 : GridBox 45056 49152 0 1 :=
  partsB g734 g735

theorem g737 : GridBox 40960 49152 0 1 :=
  partsB g733 g736

theorem g738 : GridBox 32768 49152 0 1 :=
  partsB g730 g737

theorem g741 : GridBox 49152 53248 0 1 :=
  partsB g739 g740

theorem g744 : GridBox 53248 57344 0 1 :=
  partsB g742 g743

theorem g745 : GridBox 49152 57344 0 1 :=
  partsB g741 g744

theorem g748 : GridBox 57344 61440 0 1 :=
  partsB g746 g747

theorem g751 : GridBox 61440 65536 0 1 :=
  partsB g749 g750

theorem g752 : GridBox 57344 65536 0 1 :=
  partsB g748 g751

theorem g753 : GridBox 49152 65536 0 1 :=
  partsB g745 g752

theorem g754 : GridBox 32768 65536 0 1 :=
  partsB g738 g753

theorem g757 : GridBox 32768 36864 1 2 :=
  partsB g755 g756

theorem g760 : GridBox 36864 40960 1 2 :=
  partsB g758 g759

theorem g761 : GridBox 32768 40960 1 2 :=
  partsB g757 g760

theorem g764 : GridBox 40960 45056 1 2 :=
  partsB g762 g763

theorem g767 : GridBox 45056 49152 1 2 :=
  partsB g765 g766

theorem g768 : GridBox 40960 49152 1 2 :=
  partsB g764 g767

theorem g769 : GridBox 32768 49152 1 2 :=
  partsB g761 g768

theorem g772 : GridBox 49152 53248 1 2 :=
  partsB g770 g771

theorem g775 : GridBox 53248 57344 1 2 :=
  partsB g773 g774

theorem g776 : GridBox 49152 57344 1 2 :=
  partsB g772 g775

theorem g779 : GridBox 57344 61440 1 2 :=
  partsB g777 g778

theorem g782 : GridBox 61440 65536 1 2 :=
  partsB g780 g781

theorem g783 : GridBox 57344 65536 1 2 :=
  partsB g779 g782

theorem g784 : GridBox 49152 65536 1 2 :=
  partsB g776 g783

theorem g785 : GridBox 32768 65536 1 2 :=
  partsB g769 g784

theorem g786 : GridBox 32768 65536 0 2 :=
  partsC g754 g785

theorem g789 : GridBox 32768 36864 2 3 :=
  partsB g787 g788

theorem g792 : GridBox 36864 40960 2 3 :=
  partsB g790 g791

theorem g793 : GridBox 32768 40960 2 3 :=
  partsB g789 g792

theorem g796 : GridBox 40960 45056 2 3 :=
  partsB g794 g795

theorem g799 : GridBox 45056 49152 2 3 :=
  partsB g797 g798

theorem g800 : GridBox 40960 49152 2 3 :=
  partsB g796 g799

theorem g801 : GridBox 32768 49152 2 3 :=
  partsB g793 g800

theorem g804 : GridBox 32768 36864 3 4 :=
  partsB g802 g803

theorem g807 : GridBox 36864 40960 3 4 :=
  partsB g805 g806

theorem g808 : GridBox 32768 40960 3 4 :=
  partsB g804 g807

theorem g811 : GridBox 40960 45056 3 4 :=
  partsB g809 g810

theorem g814 : GridBox 45056 49152 3 4 :=
  partsB g812 g813

theorem g815 : GridBox 40960 49152 3 4 :=
  partsB g811 g814

theorem g816 : GridBox 32768 49152 3 4 :=
  partsB g808 g815

theorem g817 : GridBox 32768 49152 2 4 :=
  partsC g801 g816

theorem g820 : GridBox 49152 53248 2 3 :=
  partsB g818 g819

theorem g823 : GridBox 53248 57344 2 3 :=
  partsB g821 g822

theorem g824 : GridBox 49152 57344 2 3 :=
  partsB g820 g823

theorem g827 : GridBox 57344 61440 2 3 :=
  partsB g825 g826

theorem g830 : GridBox 61440 65536 2 3 :=
  partsB g828 g829

theorem g831 : GridBox 57344 65536 2 3 :=
  partsB g827 g830

theorem g832 : GridBox 49152 65536 2 3 :=
  partsB g824 g831

theorem g835 : GridBox 49152 53248 3 4 :=
  partsB g833 g834

theorem g838 : GridBox 53248 57344 3 4 :=
  partsB g836 g837

theorem g839 : GridBox 49152 57344 3 4 :=
  partsB g835 g838

theorem g842 : GridBox 57344 61440 3 4 :=
  partsB g840 g841

theorem g845 : GridBox 61440 65536 3 4 :=
  partsB g843 g844

theorem g846 : GridBox 57344 65536 3 4 :=
  partsB g842 g845

theorem g847 : GridBox 49152 65536 3 4 :=
  partsB g839 g846

theorem g848 : GridBox 49152 65536 2 4 :=
  partsC g832 g847

theorem g849 : GridBox 32768 65536 2 4 :=
  partsB g817 g848

theorem g850 : GridBox 32768 65536 0 4 :=
  partsC g786 g849

theorem g853 : GridBox 32768 36864 4 5 :=
  partsB g851 g852

theorem g856 : GridBox 36864 40960 4 5 :=
  partsB g854 g855

theorem g857 : GridBox 32768 40960 4 5 :=
  partsB g853 g856

theorem g860 : GridBox 32768 36864 5 6 :=
  partsB g858 g859

theorem g863 : GridBox 36864 40960 5 6 :=
  partsB g861 g862

theorem g864 : GridBox 32768 40960 5 6 :=
  partsB g860 g863

theorem g865 : GridBox 32768 40960 4 6 :=
  partsC g857 g864

theorem g868 : GridBox 40960 45056 4 5 :=
  partsB g866 g867

theorem g871 : GridBox 45056 49152 4 5 :=
  partsB g869 g870

theorem g872 : GridBox 40960 49152 4 5 :=
  partsB g868 g871

theorem g874 : GridBox 40960 49152 4 6 :=
  partsC g872 g873

theorem g875 : GridBox 32768 49152 4 6 :=
  partsB g865 g874

theorem g877 : GridBox 32768 65536 4 6 :=
  partsB g875 g876

theorem g879 : GridBox 32768 65536 4 8 :=
  partsC g877 g878

theorem g880 : GridBox 32768 65536 0 8 :=
  partsC g850 g879

theorem g882 : GridBox 32768 65536 0 16 :=
  partsC g880 g881

theorem g884 : GridBox 32768 65536 0 32 :=
  partsC g882 g883

theorem g886 : GridBox 32768 65536 0 64 :=
  partsC g884 g885

theorem g888 : GridBox 32768 65536 0 128 :=
  partsC g886 g887

theorem g890 : GridBox 32768 65536 0 256 :=
  partsC g888 g889

theorem g892 : GridBox 32768 65536 0 512 :=
  partsC g890 g891

theorem g894 : GridBox 32768 65536 0 1024 :=
  partsC g892 g893

theorem g895 : GridBox 0 65536 0 1024 :=
  partsB g723 g894

theorem g898 : GridBox 0 4 1024 2048 :=
  partsB g896 g897

theorem g901 : GridBox 4 8 1024 2048 :=
  partsC g899 g900

theorem g902 : GridBox 0 8 1024 2048 :=
  partsB g898 g901

theorem g905 : GridBox 8 16 1024 1536 :=
  partsB g903 g904

theorem g907 : GridBox 8 16 1024 2048 :=
  partsC g905 g906

theorem g908 : GridBox 0 16 1024 2048 :=
  partsB g902 g907

theorem g910 : GridBox 0 32 1024 2048 :=
  partsB g908 g909

theorem g912 : GridBox 0 64 1024 2048 :=
  partsB g910 g911

theorem g914 : GridBox 0 128 1024 2048 :=
  partsB g912 g913

theorem g916 : GridBox 0 256 1024 2048 :=
  partsB g914 g915

theorem g918 : GridBox 0 512 1024 2048 :=
  partsB g916 g917

theorem g920 : GridBox 0 1024 1024 2048 :=
  partsB g918 g919

theorem g922 : GridBox 0 2048 1024 2048 :=
  partsB g920 g921

theorem g924 : GridBox 0 4096 1024 2048 :=
  partsB g922 g923

theorem g926 : GridBox 0 8192 1024 2048 :=
  partsB g924 g925

theorem g928 : GridBox 0 16384 1024 2048 :=
  partsB g926 g927

theorem g930 : GridBox 0 32768 1024 2048 :=
  partsB g928 g929

theorem g932 : GridBox 0 65536 1024 2048 :=
  partsB g930 g931

theorem g933 : GridBox 0 65536 0 2048 :=
  partsC g895 g932

theorem g936 : GridBox 65536 69632 0 1 :=
  partsB g934 g935

theorem g939 : GridBox 69632 73728 0 1 :=
  partsB g937 g938

theorem g940 : GridBox 65536 73728 0 1 :=
  partsB g936 g939

theorem g943 : GridBox 73728 77824 0 1 :=
  partsB g941 g942

theorem g946 : GridBox 77824 81920 0 1 :=
  partsB g944 g945

theorem g947 : GridBox 73728 81920 0 1 :=
  partsB g943 g946

theorem g948 : GridBox 65536 81920 0 1 :=
  partsB g940 g947

theorem g951 : GridBox 81920 86016 0 1 :=
  partsB g949 g950

theorem g954 : GridBox 86016 90112 0 1 :=
  partsB g952 g953

theorem g955 : GridBox 81920 90112 0 1 :=
  partsB g951 g954

theorem g958 : GridBox 90112 94208 0 1 :=
  partsB g956 g957

theorem g961 : GridBox 94208 98304 0 1 :=
  partsB g959 g960

theorem g962 : GridBox 90112 98304 0 1 :=
  partsB g958 g961

theorem g963 : GridBox 81920 98304 0 1 :=
  partsB g955 g962

theorem g964 : GridBox 65536 98304 0 1 :=
  partsB g948 g963

theorem g967 : GridBox 98304 102400 0 1 :=
  partsB g965 g966

theorem g970 : GridBox 102400 106496 0 1 :=
  partsB g968 g969

theorem g971 : GridBox 98304 106496 0 1 :=
  partsB g967 g970

theorem g974 : GridBox 106496 110592 0 1 :=
  partsB g972 g973

theorem g977 : GridBox 110592 114688 0 1 :=
  partsB g975 g976

theorem g978 : GridBox 106496 114688 0 1 :=
  partsB g974 g977

theorem g979 : GridBox 98304 114688 0 1 :=
  partsB g971 g978

theorem g982 : GridBox 114688 118784 0 1 :=
  partsB g980 g981

theorem g985 : GridBox 118784 122880 0 1 :=
  partsB g983 g984

theorem g986 : GridBox 114688 122880 0 1 :=
  partsB g982 g985

theorem g989 : GridBox 122880 126976 0 1 :=
  partsB g987 g988

theorem g992 : GridBox 126976 131072 0 1 :=
  partsB g990 g991

theorem g993 : GridBox 122880 131072 0 1 :=
  partsB g989 g992

theorem g994 : GridBox 114688 131072 0 1 :=
  partsB g986 g993

theorem g995 : GridBox 98304 131072 0 1 :=
  partsB g979 g994

theorem g996 : GridBox 65536 131072 0 1 :=
  partsB g964 g995

theorem g999 : GridBox 65536 69632 1 2 :=
  partsB g997 g998

theorem g1002 : GridBox 69632 73728 1 2 :=
  partsB g1000 g1001

theorem g1003 : GridBox 65536 73728 1 2 :=
  partsB g999 g1002

theorem g1006 : GridBox 73728 77824 1 2 :=
  partsB g1004 g1005

theorem g1009 : GridBox 77824 81920 1 2 :=
  partsB g1007 g1008

theorem g1010 : GridBox 73728 81920 1 2 :=
  partsB g1006 g1009

theorem g1011 : GridBox 65536 81920 1 2 :=
  partsB g1003 g1010

theorem g1014 : GridBox 81920 86016 1 2 :=
  partsB g1012 g1013

theorem g1017 : GridBox 86016 90112 1 2 :=
  partsB g1015 g1016

theorem g1018 : GridBox 81920 90112 1 2 :=
  partsB g1014 g1017

theorem g1021 : GridBox 90112 94208 1 2 :=
  partsB g1019 g1020

theorem g1024 : GridBox 94208 98304 1 2 :=
  partsB g1022 g1023

theorem g1025 : GridBox 90112 98304 1 2 :=
  partsB g1021 g1024

theorem g1026 : GridBox 81920 98304 1 2 :=
  partsB g1018 g1025

theorem g1027 : GridBox 65536 98304 1 2 :=
  partsB g1011 g1026

theorem g1030 : GridBox 98304 102400 1 2 :=
  partsB g1028 g1029

theorem g1033 : GridBox 102400 106496 1 2 :=
  partsB g1031 g1032

theorem g1034 : GridBox 98304 106496 1 2 :=
  partsB g1030 g1033

theorem g1037 : GridBox 106496 110592 1 2 :=
  partsB g1035 g1036

theorem g1040 : GridBox 110592 114688 1 2 :=
  partsB g1038 g1039

theorem g1041 : GridBox 106496 114688 1 2 :=
  partsB g1037 g1040

theorem g1042 : GridBox 98304 114688 1 2 :=
  partsB g1034 g1041

theorem g1045 : GridBox 114688 118784 1 2 :=
  partsB g1043 g1044

theorem g1048 : GridBox 118784 122880 1 2 :=
  partsB g1046 g1047

theorem g1049 : GridBox 114688 122880 1 2 :=
  partsB g1045 g1048

theorem g1052 : GridBox 122880 126976 1 2 :=
  partsB g1050 g1051

theorem g1055 : GridBox 126976 131072 1 2 :=
  partsB g1053 g1054

theorem g1056 : GridBox 122880 131072 1 2 :=
  partsB g1052 g1055

theorem g1057 : GridBox 114688 131072 1 2 :=
  partsB g1049 g1056

theorem g1058 : GridBox 98304 131072 1 2 :=
  partsB g1042 g1057

theorem g1059 : GridBox 65536 131072 1 2 :=
  partsB g1027 g1058

theorem g1060 : GridBox 65536 131072 0 2 :=
  partsC g996 g1059

theorem g1063 : GridBox 65536 69632 2 3 :=
  partsB g1061 g1062

theorem g1066 : GridBox 69632 73728 2 3 :=
  partsB g1064 g1065

theorem g1067 : GridBox 65536 73728 2 3 :=
  partsB g1063 g1066

theorem g1070 : GridBox 73728 77824 2 3 :=
  partsB g1068 g1069

theorem g1073 : GridBox 77824 81920 2 3 :=
  partsB g1071 g1072

theorem g1074 : GridBox 73728 81920 2 3 :=
  partsB g1070 g1073

theorem g1075 : GridBox 65536 81920 2 3 :=
  partsB g1067 g1074

theorem g1078 : GridBox 81920 86016 2 3 :=
  partsB g1076 g1077

theorem g1081 : GridBox 86016 90112 2 3 :=
  partsB g1079 g1080

theorem g1082 : GridBox 81920 90112 2 3 :=
  partsB g1078 g1081

theorem g1084 : GridBox 81920 98304 2 3 :=
  partsB g1082 g1083

theorem g1085 : GridBox 65536 98304 2 3 :=
  partsB g1075 g1084

theorem g1088 : GridBox 65536 69632 3 4 :=
  partsB g1086 g1087

theorem g1090 : GridBox 65536 73728 3 4 :=
  partsB g1088 g1089

theorem g1092 : GridBox 65536 81920 3 4 :=
  partsB g1090 g1091

theorem g1094 : GridBox 65536 98304 3 4 :=
  partsB g1092 g1093

theorem g1095 : GridBox 65536 98304 2 4 :=
  partsC g1085 g1094

theorem g1097 : GridBox 65536 131072 2 4 :=
  partsB g1095 g1096

theorem g1098 : GridBox 65536 131072 0 4 :=
  partsC g1060 g1097

theorem g1100 : GridBox 65536 131072 0 8 :=
  partsC g1098 g1099

theorem g1102 : GridBox 65536 131072 0 16 :=
  partsC g1100 g1101

theorem g1104 : GridBox 65536 131072 0 32 :=
  partsC g1102 g1103

theorem g1106 : GridBox 65536 131072 0 64 :=
  partsC g1104 g1105

theorem g1108 : GridBox 65536 131072 0 128 :=
  partsC g1106 g1107

theorem g1110 : GridBox 65536 131072 0 256 :=
  partsC g1108 g1109

theorem g1112 : GridBox 65536 131072 0 512 :=
  partsC g1110 g1111

theorem g1114 : GridBox 65536 131072 0 1024 :=
  partsC g1112 g1113

theorem g1116 : GridBox 65536 131072 0 2048 :=
  partsC g1114 g1115

theorem g1117 : GridBox 0 131072 0 2048 :=
  partsB g933 g1116

theorem g1120 : GridBox 131072 135168 0 1 :=
  partsB g1118 g1119

theorem g1123 : GridBox 135168 139264 0 1 :=
  partsB g1121 g1122

theorem g1124 : GridBox 131072 139264 0 1 :=
  partsB g1120 g1123

theorem g1127 : GridBox 139264 143360 0 1 :=
  partsB g1125 g1126

theorem g1130 : GridBox 143360 147456 0 1 :=
  partsB g1128 g1129

theorem g1131 : GridBox 139264 147456 0 1 :=
  partsB g1127 g1130

theorem g1132 : GridBox 131072 147456 0 1 :=
  partsB g1124 g1131

theorem g1135 : GridBox 147456 151552 0 1 :=
  partsB g1133 g1134

theorem g1138 : GridBox 151552 155648 0 1 :=
  partsB g1136 g1137

theorem g1139 : GridBox 147456 155648 0 1 :=
  partsB g1135 g1138

theorem g1142 : GridBox 155648 159744 0 1 :=
  partsB g1140 g1141

theorem g1145 : GridBox 159744 163840 0 1 :=
  partsB g1143 g1144

theorem g1146 : GridBox 155648 163840 0 1 :=
  partsB g1142 g1145

theorem g1147 : GridBox 147456 163840 0 1 :=
  partsB g1139 g1146

theorem g1148 : GridBox 131072 163840 0 1 :=
  partsB g1132 g1147

theorem g1151 : GridBox 163840 167936 0 1 :=
  partsB g1149 g1150

theorem g1154 : GridBox 167936 172032 0 1 :=
  partsB g1152 g1153

theorem g1155 : GridBox 163840 172032 0 1 :=
  partsB g1151 g1154

theorem g1158 : GridBox 172032 176128 0 1 :=
  partsB g1156 g1157

theorem g1161 : GridBox 176128 180224 0 1 :=
  partsB g1159 g1160

theorem g1162 : GridBox 172032 180224 0 1 :=
  partsB g1158 g1161

theorem g1163 : GridBox 163840 180224 0 1 :=
  partsB g1155 g1162

theorem g1166 : GridBox 180224 184320 0 1 :=
  partsB g1164 g1165

theorem g1169 : GridBox 184320 188416 0 1 :=
  partsB g1167 g1168

theorem g1170 : GridBox 180224 188416 0 1 :=
  partsB g1166 g1169

theorem g1173 : GridBox 188416 192512 0 1 :=
  partsB g1171 g1172

theorem g1176 : GridBox 192512 196608 0 1 :=
  partsB g1174 g1175

theorem g1177 : GridBox 188416 196608 0 1 :=
  partsB g1173 g1176

theorem g1178 : GridBox 180224 196608 0 1 :=
  partsB g1170 g1177

theorem g1179 : GridBox 163840 196608 0 1 :=
  partsB g1163 g1178

theorem g1180 : GridBox 131072 196608 0 1 :=
  partsB g1148 g1179

theorem g1183 : GridBox 196608 200704 0 1 :=
  partsB g1181 g1182

theorem g1186 : GridBox 200704 204800 0 1 :=
  partsB g1184 g1185

theorem g1187 : GridBox 196608 204800 0 1 :=
  partsB g1183 g1186

theorem g1190 : GridBox 204800 208896 0 1 :=
  partsB g1188 g1189

theorem g1193 : GridBox 208896 212992 0 1 :=
  partsB g1191 g1192

theorem g1194 : GridBox 204800 212992 0 1 :=
  partsB g1190 g1193

theorem g1195 : GridBox 196608 212992 0 1 :=
  partsB g1187 g1194

theorem g1198 : GridBox 212992 217088 0 1 :=
  partsB g1196 g1197

theorem g1201 : GridBox 217088 221184 0 1 :=
  partsB g1199 g1200

theorem g1202 : GridBox 212992 221184 0 1 :=
  partsB g1198 g1201

theorem g1205 : GridBox 221184 225280 0 1 :=
  partsB g1203 g1204

theorem g1208 : GridBox 225280 229376 0 1 :=
  partsB g1206 g1207

theorem g1209 : GridBox 221184 229376 0 1 :=
  partsB g1205 g1208

theorem g1210 : GridBox 212992 229376 0 1 :=
  partsB g1202 g1209

theorem g1211 : GridBox 196608 229376 0 1 :=
  partsB g1195 g1210

theorem g1214 : GridBox 229376 233472 0 1 :=
  partsB g1212 g1213

theorem g1217 : GridBox 233472 237568 0 1 :=
  partsB g1215 g1216

theorem g1218 : GridBox 229376 237568 0 1 :=
  partsB g1214 g1217

theorem g1221 : GridBox 237568 241664 0 1 :=
  partsB g1219 g1220

theorem g1224 : GridBox 241664 245760 0 1 :=
  partsB g1222 g1223

theorem g1225 : GridBox 237568 245760 0 1 :=
  partsB g1221 g1224

theorem g1226 : GridBox 229376 245760 0 1 :=
  partsB g1218 g1225

theorem g1229 : GridBox 245760 249856 0 1 :=
  partsB g1227 g1228

theorem g1232 : GridBox 249856 253952 0 1 :=
  partsB g1230 g1231

theorem g1233 : GridBox 245760 253952 0 1 :=
  partsB g1229 g1232

theorem g1236 : GridBox 253952 258048 0 1 :=
  partsB g1234 g1235

theorem g1239 : GridBox 258048 262144 0 1 :=
  partsB g1237 g1238

theorem g1240 : GridBox 253952 262144 0 1 :=
  partsB g1236 g1239

theorem g1241 : GridBox 245760 262144 0 1 :=
  partsB g1233 g1240

theorem g1242 : GridBox 229376 262144 0 1 :=
  partsB g1226 g1241

theorem g1243 : GridBox 196608 262144 0 1 :=
  partsB g1211 g1242

theorem g1244 : GridBox 131072 262144 0 1 :=
  partsB g1180 g1243

theorem g1247 : GridBox 131072 135168 1 2 :=
  partsB g1245 g1246

theorem g1250 : GridBox 135168 139264 1 2 :=
  partsB g1248 g1249

theorem g1251 : GridBox 131072 139264 1 2 :=
  partsB g1247 g1250

theorem g1254 : GridBox 139264 143360 1 2 :=
  partsB g1252 g1253

theorem g1257 : GridBox 143360 147456 1 2 :=
  partsB g1255 g1256

theorem g1258 : GridBox 139264 147456 1 2 :=
  partsB g1254 g1257

theorem g1259 : GridBox 131072 147456 1 2 :=
  partsB g1251 g1258

theorem g1262 : GridBox 147456 151552 1 2 :=
  partsB g1260 g1261

theorem g1265 : GridBox 151552 155648 1 2 :=
  partsB g1263 g1264

theorem g1266 : GridBox 147456 155648 1 2 :=
  partsB g1262 g1265

theorem g1269 : GridBox 155648 159744 1 2 :=
  partsB g1267 g1268

theorem g1272 : GridBox 159744 163840 1 2 :=
  partsB g1270 g1271

theorem g1273 : GridBox 155648 163840 1 2 :=
  partsB g1269 g1272

theorem g1274 : GridBox 147456 163840 1 2 :=
  partsB g1266 g1273

theorem g1275 : GridBox 131072 163840 1 2 :=
  partsB g1259 g1274

theorem g1278 : GridBox 163840 167936 1 2 :=
  partsB g1276 g1277

theorem g1281 : GridBox 167936 172032 1 2 :=
  partsB g1279 g1280

theorem g1282 : GridBox 163840 172032 1 2 :=
  partsB g1278 g1281

theorem g1284 : GridBox 163840 180224 1 2 :=
  partsB g1282 g1283

theorem g1286 : GridBox 163840 196608 1 2 :=
  partsB g1284 g1285

theorem g1287 : GridBox 131072 196608 1 2 :=
  partsB g1275 g1286

theorem g1289 : GridBox 131072 262144 1 2 :=
  partsB g1287 g1288

theorem g1290 : GridBox 131072 262144 0 2 :=
  partsC g1244 g1289

theorem g1292 : GridBox 131072 262144 0 4 :=
  partsC g1290 g1291

theorem g1294 : GridBox 131072 262144 0 8 :=
  partsC g1292 g1293

theorem g1296 : GridBox 131072 262144 0 16 :=
  partsC g1294 g1295

theorem g1298 : GridBox 131072 262144 0 32 :=
  partsC g1296 g1297

theorem g1300 : GridBox 131072 262144 0 64 :=
  partsC g1298 g1299

theorem g1302 : GridBox 131072 262144 0 128 :=
  partsC g1300 g1301

theorem g1304 : GridBox 131072 262144 0 256 :=
  partsC g1302 g1303

theorem g1306 : GridBox 131072 262144 0 512 :=
  partsC g1304 g1305

theorem g1308 : GridBox 131072 262144 0 1024 :=
  partsC g1306 g1307

theorem g1310 : GridBox 131072 262144 0 2048 :=
  partsC g1308 g1309

theorem g1311 : GridBox 0 262144 0 2048 :=
  partsB g1117 g1310

theorem g1314 : GridBox 0 2 2048 4096 :=
  partsB g1312 g1313

theorem g1317 : GridBox 2 4 2048 4096 :=
  partsC g1315 g1316

theorem g1318 : GridBox 0 4 2048 4096 :=
  partsB g1314 g1317

theorem g1321 : GridBox 4 8 2048 3072 :=
  partsC g1319 g1320

theorem g1323 : GridBox 4 8 2048 4096 :=
  partsC g1321 g1322

theorem g1324 : GridBox 0 8 2048 4096 :=
  partsB g1318 g1323

theorem g1326 : GridBox 0 16 2048 4096 :=
  partsB g1324 g1325

theorem g1328 : GridBox 0 32 2048 4096 :=
  partsB g1326 g1327

theorem g1330 : GridBox 0 64 2048 4096 :=
  partsB g1328 g1329

theorem g1332 : GridBox 0 128 2048 4096 :=
  partsB g1330 g1331

theorem g1334 : GridBox 0 256 2048 4096 :=
  partsB g1332 g1333

theorem g1336 : GridBox 0 512 2048 4096 :=
  partsB g1334 g1335

theorem g1338 : GridBox 0 1024 2048 4096 :=
  partsB g1336 g1337

theorem g1340 : GridBox 0 2048 2048 4096 :=
  partsB g1338 g1339

theorem g1342 : GridBox 0 4096 2048 4096 :=
  partsB g1340 g1341

theorem g1344 : GridBox 0 8192 2048 4096 :=
  partsB g1342 g1343

theorem g1346 : GridBox 0 16384 2048 4096 :=
  partsB g1344 g1345

theorem g1348 : GridBox 0 32768 2048 4096 :=
  partsB g1346 g1347

theorem g1350 : GridBox 0 65536 2048 4096 :=
  partsB g1348 g1349

theorem g1352 : GridBox 0 131072 2048 4096 :=
  partsB g1350 g1351

theorem g1354 : GridBox 0 262144 2048 4096 :=
  partsB g1352 g1353

theorem g1355 : GridBox 0 262144 0 4096 :=
  partsC g1311 g1354

theorem g1358 : GridBox 262144 266240 0 1 :=
  partsB g1356 g1357

theorem g1361 : GridBox 266240 270336 0 1 :=
  partsB g1359 g1360

theorem g1362 : GridBox 262144 270336 0 1 :=
  partsB g1358 g1361

theorem g1365 : GridBox 270336 274432 0 1 :=
  partsB g1363 g1364

theorem g1368 : GridBox 274432 278528 0 1 :=
  partsB g1366 g1367

theorem g1369 : GridBox 270336 278528 0 1 :=
  partsB g1365 g1368

theorem g1370 : GridBox 262144 278528 0 1 :=
  partsB g1362 g1369

theorem g1373 : GridBox 278528 282624 0 1 :=
  partsB g1371 g1372

theorem g1376 : GridBox 282624 286720 0 1 :=
  partsB g1374 g1375

theorem g1377 : GridBox 278528 286720 0 1 :=
  partsB g1373 g1376

theorem g1380 : GridBox 286720 290816 0 1 :=
  partsB g1378 g1379

theorem g1383 : GridBox 290816 294912 0 1 :=
  partsB g1381 g1382

theorem g1384 : GridBox 286720 294912 0 1 :=
  partsB g1380 g1383

theorem g1385 : GridBox 278528 294912 0 1 :=
  partsB g1377 g1384

theorem g1386 : GridBox 262144 294912 0 1 :=
  partsB g1370 g1385

theorem g1389 : GridBox 294912 299008 0 1 :=
  partsB g1387 g1388

theorem g1392 : GridBox 299008 303104 0 1 :=
  partsB g1390 g1391

theorem g1393 : GridBox 294912 303104 0 1 :=
  partsB g1389 g1392

theorem g1396 : GridBox 303104 307200 0 1 :=
  partsB g1394 g1395

theorem g1399 : GridBox 307200 311296 0 1 :=
  partsB g1397 g1398

theorem g1400 : GridBox 303104 311296 0 1 :=
  partsB g1396 g1399

theorem g1401 : GridBox 294912 311296 0 1 :=
  partsB g1393 g1400

theorem g1404 : GridBox 311296 315392 0 1 :=
  partsB g1402 g1403

theorem g1407 : GridBox 315392 319488 0 1 :=
  partsB g1405 g1406

theorem g1408 : GridBox 311296 319488 0 1 :=
  partsB g1404 g1407

theorem g1411 : GridBox 319488 323584 0 1 :=
  partsB g1409 g1410

theorem g1414 : GridBox 323584 327680 0 1 :=
  partsB g1412 g1413

theorem g1415 : GridBox 319488 327680 0 1 :=
  partsB g1411 g1414

theorem g1416 : GridBox 311296 327680 0 1 :=
  partsB g1408 g1415

theorem g1417 : GridBox 294912 327680 0 1 :=
  partsB g1401 g1416

theorem g1418 : GridBox 262144 327680 0 1 :=
  partsB g1386 g1417

theorem g1421 : GridBox 327680 331776 0 1 :=
  partsB g1419 g1420

theorem g1424 : GridBox 331776 335872 0 1 :=
  partsB g1422 g1423

theorem g1425 : GridBox 327680 335872 0 1 :=
  partsB g1421 g1424

theorem g1428 : GridBox 335872 339968 0 1 :=
  partsB g1426 g1427

theorem g1431 : GridBox 339968 344064 0 1 :=
  partsB g1429 g1430

theorem g1432 : GridBox 335872 344064 0 1 :=
  partsB g1428 g1431

theorem g1433 : GridBox 327680 344064 0 1 :=
  partsB g1425 g1432

theorem g1436 : GridBox 344064 348160 0 1 :=
  partsB g1434 g1435

theorem g1439 : GridBox 348160 352256 0 1 :=
  partsB g1437 g1438

theorem g1440 : GridBox 344064 352256 0 1 :=
  partsB g1436 g1439

theorem g1443 : GridBox 352256 356352 0 1 :=
  partsB g1441 g1442

theorem g1446 : GridBox 356352 360448 0 1 :=
  partsB g1444 g1445

theorem g1447 : GridBox 352256 360448 0 1 :=
  partsB g1443 g1446

theorem g1448 : GridBox 344064 360448 0 1 :=
  partsB g1440 g1447

theorem g1449 : GridBox 327680 360448 0 1 :=
  partsB g1433 g1448

theorem g1452 : GridBox 360448 364544 0 1 :=
  partsB g1450 g1451

theorem g1455 : GridBox 364544 368640 0 1 :=
  partsB g1453 g1454

theorem g1456 : GridBox 360448 368640 0 1 :=
  partsB g1452 g1455

theorem g1459 : GridBox 368640 372736 0 1 :=
  partsB g1457 g1458

theorem g1462 : GridBox 372736 376832 0 1 :=
  partsB g1460 g1461

theorem g1463 : GridBox 368640 376832 0 1 :=
  partsB g1459 g1462

theorem g1464 : GridBox 360448 376832 0 1 :=
  partsB g1456 g1463

theorem g1467 : GridBox 376832 380928 0 1 :=
  partsB g1465 g1466

theorem g1470 : GridBox 380928 385024 0 1 :=
  partsB g1468 g1469

theorem g1471 : GridBox 376832 385024 0 1 :=
  partsB g1467 g1470

theorem g1474 : GridBox 385024 389120 0 1 :=
  partsB g1472 g1473

theorem g1477 : GridBox 389120 393216 0 1 :=
  partsB g1475 g1476

theorem g1478 : GridBox 385024 393216 0 1 :=
  partsB g1474 g1477

theorem g1479 : GridBox 376832 393216 0 1 :=
  partsB g1471 g1478

theorem g1480 : GridBox 360448 393216 0 1 :=
  partsB g1464 g1479

theorem g1481 : GridBox 327680 393216 0 1 :=
  partsB g1449 g1480

theorem g1482 : GridBox 262144 393216 0 1 :=
  partsB g1418 g1481

theorem g1485 : GridBox 393216 397312 0 1 :=
  partsB g1483 g1484

theorem g1488 : GridBox 397312 401408 0 1 :=
  partsB g1486 g1487

theorem g1489 : GridBox 393216 401408 0 1 :=
  partsB g1485 g1488

theorem g1492 : GridBox 401408 405504 0 1 :=
  partsB g1490 g1491

theorem g1495 : GridBox 405504 409600 0 1 :=
  partsB g1493 g1494

theorem g1496 : GridBox 401408 409600 0 1 :=
  partsB g1492 g1495

theorem g1497 : GridBox 393216 409600 0 1 :=
  partsB g1489 g1496

theorem g1500 : GridBox 409600 413696 0 1 :=
  partsB g1498 g1499

theorem g1503 : GridBox 413696 417792 0 1 :=
  partsB g1501 g1502

theorem g1504 : GridBox 409600 417792 0 1 :=
  partsB g1500 g1503

theorem g1507 : GridBox 417792 421888 0 1 :=
  partsB g1505 g1506

theorem g1510 : GridBox 421888 425984 0 1 :=
  partsB g1508 g1509

theorem g1511 : GridBox 417792 425984 0 1 :=
  partsB g1507 g1510

theorem g1512 : GridBox 409600 425984 0 1 :=
  partsB g1504 g1511

theorem g1513 : GridBox 393216 425984 0 1 :=
  partsB g1497 g1512

theorem g1516 : GridBox 425984 430080 0 1 :=
  partsB g1514 g1515

theorem g1519 : GridBox 430080 434176 0 1 :=
  partsB g1517 g1518

theorem g1520 : GridBox 425984 434176 0 1 :=
  partsB g1516 g1519

theorem g1523 : GridBox 434176 438272 0 1 :=
  partsB g1521 g1522

theorem g1526 : GridBox 438272 442368 0 1 :=
  partsB g1524 g1525

theorem g1527 : GridBox 434176 442368 0 1 :=
  partsB g1523 g1526

theorem g1528 : GridBox 425984 442368 0 1 :=
  partsB g1520 g1527

theorem g1531 : GridBox 442368 446464 0 1 :=
  partsB g1529 g1530

theorem g1534 : GridBox 446464 450560 0 1 :=
  partsB g1532 g1533

theorem g1535 : GridBox 442368 450560 0 1 :=
  partsB g1531 g1534

theorem g1538 : GridBox 450560 454656 0 1 :=
  partsB g1536 g1537

theorem g1541 : GridBox 454656 458752 0 1 :=
  partsB g1539 g1540

theorem g1542 : GridBox 450560 458752 0 1 :=
  partsB g1538 g1541

theorem g1543 : GridBox 442368 458752 0 1 :=
  partsB g1535 g1542

theorem g1544 : GridBox 425984 458752 0 1 :=
  partsB g1528 g1543

theorem g1545 : GridBox 393216 458752 0 1 :=
  partsB g1513 g1544

theorem g1548 : GridBox 458752 462848 0 1 :=
  partsB g1546 g1547

theorem g1551 : GridBox 462848 466944 0 1 :=
  partsB g1549 g1550

theorem g1552 : GridBox 458752 466944 0 1 :=
  partsB g1548 g1551

theorem g1555 : GridBox 466944 471040 0 1 :=
  partsB g1553 g1554

theorem g1558 : GridBox 471040 475136 0 1 :=
  partsB g1556 g1557

theorem g1559 : GridBox 466944 475136 0 1 :=
  partsB g1555 g1558

theorem g1560 : GridBox 458752 475136 0 1 :=
  partsB g1552 g1559

theorem g1563 : GridBox 475136 479232 0 1 :=
  partsB g1561 g1562

theorem g1566 : GridBox 479232 483328 0 1 :=
  partsB g1564 g1565

theorem g1567 : GridBox 475136 483328 0 1 :=
  partsB g1563 g1566

theorem g1570 : GridBox 483328 487424 0 1 :=
  partsB g1568 g1569

theorem g1573 : GridBox 487424 491520 0 1 :=
  partsB g1571 g1572

theorem g1574 : GridBox 483328 491520 0 1 :=
  partsB g1570 g1573

theorem g1575 : GridBox 475136 491520 0 1 :=
  partsB g1567 g1574

theorem g1576 : GridBox 458752 491520 0 1 :=
  partsB g1560 g1575

theorem g1579 : GridBox 491520 495616 0 1 :=
  partsB g1577 g1578

theorem g1582 : GridBox 495616 499712 0 1 :=
  partsB g1580 g1581

theorem g1583 : GridBox 491520 499712 0 1 :=
  partsB g1579 g1582

theorem g1586 : GridBox 499712 503808 0 1 :=
  partsB g1584 g1585

theorem g1589 : GridBox 503808 507904 0 1 :=
  partsB g1587 g1588

theorem g1590 : GridBox 499712 507904 0 1 :=
  partsB g1586 g1589

theorem g1591 : GridBox 491520 507904 0 1 :=
  partsB g1583 g1590

theorem g1594 : GridBox 507904 512000 0 1 :=
  partsB g1592 g1593

theorem g1597 : GridBox 512000 516096 0 1 :=
  partsB g1595 g1596

theorem g1598 : GridBox 507904 516096 0 1 :=
  partsB g1594 g1597

theorem g1601 : GridBox 516096 520192 0 1 :=
  partsB g1599 g1600

theorem g1604 : GridBox 520192 524288 0 1 :=
  partsB g1602 g1603

theorem g1605 : GridBox 516096 524288 0 1 :=
  partsB g1601 g1604

theorem g1606 : GridBox 507904 524288 0 1 :=
  partsB g1598 g1605

theorem g1607 : GridBox 491520 524288 0 1 :=
  partsB g1591 g1606

theorem g1608 : GridBox 458752 524288 0 1 :=
  partsB g1576 g1607

theorem g1609 : GridBox 393216 524288 0 1 :=
  partsB g1545 g1608

theorem g1610 : GridBox 262144 524288 0 1 :=
  partsB g1482 g1609

theorem g1612 : GridBox 262144 524288 0 2 :=
  partsC g1610 g1611

theorem g1614 : GridBox 262144 524288 0 4 :=
  partsC g1612 g1613

theorem g1616 : GridBox 262144 524288 0 8 :=
  partsC g1614 g1615

theorem g1618 : GridBox 262144 524288 0 16 :=
  partsC g1616 g1617

theorem g1620 : GridBox 262144 524288 0 32 :=
  partsC g1618 g1619

theorem g1622 : GridBox 262144 524288 0 64 :=
  partsC g1620 g1621

theorem g1624 : GridBox 262144 524288 0 128 :=
  partsC g1622 g1623

theorem g1626 : GridBox 262144 524288 0 256 :=
  partsC g1624 g1625

theorem g1628 : GridBox 262144 524288 0 512 :=
  partsC g1626 g1627

theorem g1630 : GridBox 262144 524288 0 1024 :=
  partsC g1628 g1629

theorem g1632 : GridBox 262144 524288 0 2048 :=
  partsC g1630 g1631

theorem g1634 : GridBox 262144 524288 0 4096 :=
  partsC g1632 g1633

theorem g1635 : GridBox 0 524288 0 4096 :=
  partsB g1355 g1634

theorem g1638 : GridBox 0 1 4096 8192 :=
  partsC g1636 g1637

theorem g1640 : GridBox 0 2 4096 8192 :=
  partsB g1638 g1639

theorem g1642 : GridBox 0 4 4096 8192 :=
  partsB g1640 g1641

theorem g1644 : GridBox 0 8 4096 8192 :=
  partsB g1642 g1643

theorem g1646 : GridBox 0 16 4096 8192 :=
  partsB g1644 g1645

theorem g1648 : GridBox 0 32 4096 8192 :=
  partsB g1646 g1647

theorem g1650 : GridBox 0 64 4096 8192 :=
  partsB g1648 g1649

theorem g1652 : GridBox 0 128 4096 8192 :=
  partsB g1650 g1651

theorem g1654 : GridBox 0 256 4096 8192 :=
  partsB g1652 g1653

theorem g1656 : GridBox 0 512 4096 8192 :=
  partsB g1654 g1655

theorem g1658 : GridBox 0 1024 4096 8192 :=
  partsB g1656 g1657

theorem g1660 : GridBox 0 2048 4096 8192 :=
  partsB g1658 g1659

theorem g1662 : GridBox 0 4096 4096 8192 :=
  partsB g1660 g1661

theorem g1664 : GridBox 0 8192 4096 8192 :=
  partsB g1662 g1663

theorem g1666 : GridBox 0 16384 4096 8192 :=
  partsB g1664 g1665

theorem g1668 : GridBox 0 32768 4096 8192 :=
  partsB g1666 g1667

theorem g1670 : GridBox 0 65536 4096 8192 :=
  partsB g1668 g1669

theorem g1672 : GridBox 0 131072 4096 8192 :=
  partsB g1670 g1671

theorem g1674 : GridBox 0 262144 4096 8192 :=
  partsB g1672 g1673

theorem g1676 : GridBox 0 524288 4096 8192 :=
  partsB g1674 g1675

theorem g1677 : GridBox 0 524288 0 8192 :=
  partsC g1635 g1676

theorem g1680 : GridBox 524288 528384 0 1 :=
  partsB g1678 g1679

theorem g1683 : GridBox 528384 532480 0 1 :=
  partsB g1681 g1682

theorem g1684 : GridBox 524288 532480 0 1 :=
  partsB g1680 g1683

theorem g1687 : GridBox 532480 536576 0 1 :=
  partsB g1685 g1686

theorem g1690 : GridBox 536576 540672 0 1 :=
  partsB g1688 g1689

theorem g1691 : GridBox 532480 540672 0 1 :=
  partsB g1687 g1690

theorem g1692 : GridBox 524288 540672 0 1 :=
  partsB g1684 g1691

theorem g1695 : GridBox 540672 544768 0 1 :=
  partsB g1693 g1694

theorem g1698 : GridBox 544768 548864 0 1 :=
  partsB g1696 g1697

theorem g1699 : GridBox 540672 548864 0 1 :=
  partsB g1695 g1698

theorem g1702 : GridBox 548864 552960 0 1 :=
  partsB g1700 g1701

theorem g1705 : GridBox 552960 557056 0 1 :=
  partsB g1703 g1704

theorem g1706 : GridBox 548864 557056 0 1 :=
  partsB g1702 g1705

theorem g1707 : GridBox 540672 557056 0 1 :=
  partsB g1699 g1706

theorem g1708 : GridBox 524288 557056 0 1 :=
  partsB g1692 g1707

theorem g1711 : GridBox 557056 561152 0 1 :=
  partsB g1709 g1710

theorem g1714 : GridBox 561152 565248 0 1 :=
  partsB g1712 g1713

theorem g1715 : GridBox 557056 565248 0 1 :=
  partsB g1711 g1714

theorem g1718 : GridBox 565248 569344 0 1 :=
  partsB g1716 g1717

theorem g1721 : GridBox 569344 573440 0 1 :=
  partsB g1719 g1720

theorem g1722 : GridBox 565248 573440 0 1 :=
  partsB g1718 g1721

theorem g1723 : GridBox 557056 573440 0 1 :=
  partsB g1715 g1722

theorem g1726 : GridBox 573440 577536 0 1 :=
  partsB g1724 g1725

theorem g1729 : GridBox 577536 581632 0 1 :=
  partsB g1727 g1728

theorem g1730 : GridBox 573440 581632 0 1 :=
  partsB g1726 g1729

theorem g1733 : GridBox 581632 585728 0 1 :=
  partsB g1731 g1732

theorem g1736 : GridBox 585728 589824 0 1 :=
  partsB g1734 g1735

theorem g1737 : GridBox 581632 589824 0 1 :=
  partsB g1733 g1736

theorem g1738 : GridBox 573440 589824 0 1 :=
  partsB g1730 g1737

theorem g1739 : GridBox 557056 589824 0 1 :=
  partsB g1723 g1738

theorem g1740 : GridBox 524288 589824 0 1 :=
  partsB g1708 g1739

theorem g1743 : GridBox 589824 593920 0 1 :=
  partsB g1741 g1742

theorem g1746 : GridBox 593920 598016 0 1 :=
  partsB g1744 g1745

theorem g1747 : GridBox 589824 598016 0 1 :=
  partsB g1743 g1746

theorem g1750 : GridBox 598016 602112 0 1 :=
  partsB g1748 g1749

theorem g1753 : GridBox 602112 606208 0 1 :=
  partsB g1751 g1752

theorem g1754 : GridBox 598016 606208 0 1 :=
  partsB g1750 g1753

theorem g1755 : GridBox 589824 606208 0 1 :=
  partsB g1747 g1754

theorem g1758 : GridBox 606208 610304 0 1 :=
  partsB g1756 g1757

theorem g1761 : GridBox 610304 614400 0 1 :=
  partsB g1759 g1760

theorem g1762 : GridBox 606208 614400 0 1 :=
  partsB g1758 g1761

theorem g1765 : GridBox 614400 618496 0 1 :=
  partsB g1763 g1764

theorem g1768 : GridBox 618496 622592 0 1 :=
  partsB g1766 g1767

theorem g1769 : GridBox 614400 622592 0 1 :=
  partsB g1765 g1768

theorem g1770 : GridBox 606208 622592 0 1 :=
  partsB g1762 g1769

theorem g1771 : GridBox 589824 622592 0 1 :=
  partsB g1755 g1770

theorem g1774 : GridBox 622592 626688 0 1 :=
  partsB g1772 g1773

theorem g1777 : GridBox 626688 630784 0 1 :=
  partsB g1775 g1776

theorem g1778 : GridBox 622592 630784 0 1 :=
  partsB g1774 g1777

theorem g1781 : GridBox 630784 634880 0 1 :=
  partsB g1779 g1780

theorem g1784 : GridBox 634880 638976 0 1 :=
  partsB g1782 g1783

theorem g1785 : GridBox 630784 638976 0 1 :=
  partsB g1781 g1784

theorem g1786 : GridBox 622592 638976 0 1 :=
  partsB g1778 g1785

theorem g1789 : GridBox 638976 643072 0 1 :=
  partsB g1787 g1788

theorem g1792 : GridBox 643072 647168 0 1 :=
  partsB g1790 g1791

theorem g1793 : GridBox 638976 647168 0 1 :=
  partsB g1789 g1792

theorem g1796 : GridBox 647168 651264 0 1 :=
  partsB g1794 g1795

theorem g1799 : GridBox 651264 655360 0 1 :=
  partsB g1797 g1798

theorem g1800 : GridBox 647168 655360 0 1 :=
  partsB g1796 g1799

theorem g1801 : GridBox 638976 655360 0 1 :=
  partsB g1793 g1800

theorem g1802 : GridBox 622592 655360 0 1 :=
  partsB g1786 g1801

theorem g1803 : GridBox 589824 655360 0 1 :=
  partsB g1771 g1802

theorem g1804 : GridBox 524288 655360 0 1 :=
  partsB g1740 g1803

theorem g1807 : GridBox 655360 659456 0 1 :=
  partsB g1805 g1806

theorem g1810 : GridBox 659456 663552 0 1 :=
  partsB g1808 g1809

theorem g1811 : GridBox 655360 663552 0 1 :=
  partsB g1807 g1810

theorem g1814 : GridBox 663552 667648 0 1 :=
  partsB g1812 g1813

theorem g1817 : GridBox 667648 671744 0 1 :=
  partsB g1815 g1816

theorem g1818 : GridBox 663552 671744 0 1 :=
  partsB g1814 g1817

theorem g1819 : GridBox 655360 671744 0 1 :=
  partsB g1811 g1818

theorem g1822 : GridBox 671744 675840 0 1 :=
  partsB g1820 g1821

theorem g1825 : GridBox 675840 679936 0 1 :=
  partsB g1823 g1824

theorem g1826 : GridBox 671744 679936 0 1 :=
  partsB g1822 g1825

theorem g1829 : GridBox 679936 684032 0 1 :=
  partsB g1827 g1828

theorem g1832 : GridBox 684032 688128 0 1 :=
  partsB g1830 g1831

theorem g1833 : GridBox 679936 688128 0 1 :=
  partsB g1829 g1832

theorem g1834 : GridBox 671744 688128 0 1 :=
  partsB g1826 g1833

theorem g1835 : GridBox 655360 688128 0 1 :=
  partsB g1819 g1834

theorem g1838 : GridBox 688128 692224 0 1 :=
  partsB g1836 g1837

theorem g1841 : GridBox 692224 696320 0 1 :=
  partsB g1839 g1840

theorem g1842 : GridBox 688128 696320 0 1 :=
  partsB g1838 g1841

theorem g1845 : GridBox 696320 700416 0 1 :=
  partsB g1843 g1844

theorem g1848 : GridBox 700416 704512 0 1 :=
  partsB g1846 g1847

theorem g1849 : GridBox 696320 704512 0 1 :=
  partsB g1845 g1848

theorem g1850 : GridBox 688128 704512 0 1 :=
  partsB g1842 g1849

theorem g1853 : GridBox 704512 708608 0 1 :=
  partsB g1851 g1852

theorem g1856 : GridBox 708608 712704 0 1 :=
  partsB g1854 g1855

theorem g1857 : GridBox 704512 712704 0 1 :=
  partsB g1853 g1856

theorem g1860 : GridBox 712704 716800 0 1 :=
  partsB g1858 g1859

theorem g1863 : GridBox 716800 720896 0 1 :=
  partsB g1861 g1862

theorem g1864 : GridBox 712704 720896 0 1 :=
  partsB g1860 g1863

theorem g1865 : GridBox 704512 720896 0 1 :=
  partsB g1857 g1864

theorem g1866 : GridBox 688128 720896 0 1 :=
  partsB g1850 g1865

theorem g1867 : GridBox 655360 720896 0 1 :=
  partsB g1835 g1866

theorem g1870 : GridBox 720896 724992 0 1 :=
  partsB g1868 g1869

theorem g1873 : GridBox 724992 729088 0 1 :=
  partsB g1871 g1872

theorem g1874 : GridBox 720896 729088 0 1 :=
  partsB g1870 g1873

theorem g1877 : GridBox 729088 733184 0 1 :=
  partsB g1875 g1876

theorem g1880 : GridBox 733184 737280 0 1 :=
  partsB g1878 g1879

theorem g1881 : GridBox 729088 737280 0 1 :=
  partsB g1877 g1880

theorem g1882 : GridBox 720896 737280 0 1 :=
  partsB g1874 g1881

theorem g1885 : GridBox 737280 741376 0 1 :=
  partsB g1883 g1884

theorem g1888 : GridBox 741376 745472 0 1 :=
  partsB g1886 g1887

theorem g1889 : GridBox 737280 745472 0 1 :=
  partsB g1885 g1888

theorem g1892 : GridBox 745472 749568 0 1 :=
  partsB g1890 g1891

theorem g1895 : GridBox 749568 753664 0 1 :=
  partsB g1893 g1894

theorem g1896 : GridBox 745472 753664 0 1 :=
  partsB g1892 g1895

theorem g1897 : GridBox 737280 753664 0 1 :=
  partsB g1889 g1896

theorem g1898 : GridBox 720896 753664 0 1 :=
  partsB g1882 g1897

theorem g1901 : GridBox 753664 757760 0 1 :=
  partsB g1899 g1900

theorem g1904 : GridBox 757760 761856 0 1 :=
  partsB g1902 g1903

theorem g1905 : GridBox 753664 761856 0 1 :=
  partsB g1901 g1904

theorem g1908 : GridBox 761856 765952 0 1 :=
  partsB g1906 g1907

theorem g1911 : GridBox 765952 770048 0 1 :=
  partsB g1909 g1910

theorem g1912 : GridBox 761856 770048 0 1 :=
  partsB g1908 g1911

theorem g1913 : GridBox 753664 770048 0 1 :=
  partsB g1905 g1912

theorem g1916 : GridBox 770048 774144 0 1 :=
  partsB g1914 g1915

theorem g1919 : GridBox 774144 778240 0 1 :=
  partsB g1917 g1918

theorem g1920 : GridBox 770048 778240 0 1 :=
  partsB g1916 g1919

theorem g1923 : GridBox 778240 782336 0 1 :=
  partsB g1921 g1922

theorem g1926 : GridBox 782336 786432 0 1 :=
  partsB g1924 g1925

theorem g1927 : GridBox 778240 786432 0 1 :=
  partsB g1923 g1926

theorem g1928 : GridBox 770048 786432 0 1 :=
  partsB g1920 g1927

theorem g1929 : GridBox 753664 786432 0 1 :=
  partsB g1913 g1928

theorem g1930 : GridBox 720896 786432 0 1 :=
  partsB g1898 g1929

theorem g1931 : GridBox 655360 786432 0 1 :=
  partsB g1867 g1930

theorem g1932 : GridBox 524288 786432 0 1 :=
  partsB g1804 g1931

theorem g1935 : GridBox 786432 790528 0 1 :=
  partsB g1933 g1934

theorem g1938 : GridBox 790528 794624 0 1 :=
  partsB g1936 g1937

theorem g1939 : GridBox 786432 794624 0 1 :=
  partsB g1935 g1938

theorem g1942 : GridBox 794624 798720 0 1 :=
  partsB g1940 g1941

theorem g1945 : GridBox 798720 802816 0 1 :=
  partsB g1943 g1944

theorem g1946 : GridBox 794624 802816 0 1 :=
  partsB g1942 g1945

theorem g1947 : GridBox 786432 802816 0 1 :=
  partsB g1939 g1946

theorem g1950 : GridBox 802816 806912 0 1 :=
  partsB g1948 g1949

theorem g1953 : GridBox 806912 811008 0 1 :=
  partsB g1951 g1952

theorem g1954 : GridBox 802816 811008 0 1 :=
  partsB g1950 g1953

theorem g1957 : GridBox 811008 815104 0 1 :=
  partsB g1955 g1956

theorem g1960 : GridBox 815104 819200 0 1 :=
  partsB g1958 g1959

theorem g1961 : GridBox 811008 819200 0 1 :=
  partsB g1957 g1960

theorem g1962 : GridBox 802816 819200 0 1 :=
  partsB g1954 g1961

theorem g1963 : GridBox 786432 819200 0 1 :=
  partsB g1947 g1962

theorem g1966 : GridBox 819200 823296 0 1 :=
  partsB g1964 g1965

theorem g1969 : GridBox 823296 827392 0 1 :=
  partsB g1967 g1968

theorem g1970 : GridBox 819200 827392 0 1 :=
  partsB g1966 g1969

theorem g1973 : GridBox 827392 831488 0 1 :=
  partsB g1971 g1972

theorem g1976 : GridBox 831488 835584 0 1 :=
  partsB g1974 g1975

theorem g1977 : GridBox 827392 835584 0 1 :=
  partsB g1973 g1976

theorem g1978 : GridBox 819200 835584 0 1 :=
  partsB g1970 g1977

theorem g1981 : GridBox 835584 839680 0 1 :=
  partsB g1979 g1980

theorem g1984 : GridBox 839680 843776 0 1 :=
  partsB g1982 g1983

theorem g1985 : GridBox 835584 843776 0 1 :=
  partsB g1981 g1984

theorem g1988 : GridBox 843776 847872 0 1 :=
  partsB g1986 g1987

theorem g1991 : GridBox 847872 851968 0 1 :=
  partsB g1989 g1990

theorem g1992 : GridBox 843776 851968 0 1 :=
  partsB g1988 g1991

theorem g1993 : GridBox 835584 851968 0 1 :=
  partsB g1985 g1992

theorem g1994 : GridBox 819200 851968 0 1 :=
  partsB g1978 g1993

theorem g1995 : GridBox 786432 851968 0 1 :=
  partsB g1963 g1994

theorem g1998 : GridBox 851968 856064 0 1 :=
  partsB g1996 g1997

theorem g2001 : GridBox 856064 860160 0 1 :=
  partsB g1999 g2000

theorem g2002 : GridBox 851968 860160 0 1 :=
  partsB g1998 g2001

theorem g2005 : GridBox 860160 864256 0 1 :=
  partsB g2003 g2004

theorem g2008 : GridBox 864256 868352 0 1 :=
  partsB g2006 g2007

theorem g2009 : GridBox 860160 868352 0 1 :=
  partsB g2005 g2008

theorem g2010 : GridBox 851968 868352 0 1 :=
  partsB g2002 g2009

theorem g2013 : GridBox 868352 872448 0 1 :=
  partsB g2011 g2012

theorem g2016 : GridBox 872448 876544 0 1 :=
  partsB g2014 g2015

theorem g2017 : GridBox 868352 876544 0 1 :=
  partsB g2013 g2016

theorem g2020 : GridBox 876544 880640 0 1 :=
  partsB g2018 g2019

theorem g2023 : GridBox 880640 884736 0 1 :=
  partsB g2021 g2022

theorem g2024 : GridBox 876544 884736 0 1 :=
  partsB g2020 g2023

theorem g2025 : GridBox 868352 884736 0 1 :=
  partsB g2017 g2024

theorem g2026 : GridBox 851968 884736 0 1 :=
  partsB g2010 g2025

theorem g2029 : GridBox 884736 888832 0 1 :=
  partsB g2027 g2028

theorem g2032 : GridBox 888832 892928 0 1 :=
  partsB g2030 g2031

theorem g2033 : GridBox 884736 892928 0 1 :=
  partsB g2029 g2032

theorem g2036 : GridBox 892928 897024 0 1 :=
  partsB g2034 g2035

theorem g2039 : GridBox 897024 901120 0 1 :=
  partsB g2037 g2038

theorem g2040 : GridBox 892928 901120 0 1 :=
  partsB g2036 g2039

theorem g2041 : GridBox 884736 901120 0 1 :=
  partsB g2033 g2040

theorem g2044 : GridBox 901120 905216 0 1 :=
  partsB g2042 g2043

theorem g2047 : GridBox 905216 909312 0 1 :=
  partsB g2045 g2046

theorem g2048 : GridBox 901120 909312 0 1 :=
  partsB g2044 g2047

theorem g2051 : GridBox 909312 913408 0 1 :=
  partsB g2049 g2050

theorem g2054 : GridBox 913408 917504 0 1 :=
  partsB g2052 g2053

theorem g2055 : GridBox 909312 917504 0 1 :=
  partsB g2051 g2054

theorem g2056 : GridBox 901120 917504 0 1 :=
  partsB g2048 g2055

theorem g2057 : GridBox 884736 917504 0 1 :=
  partsB g2041 g2056

theorem g2058 : GridBox 851968 917504 0 1 :=
  partsB g2026 g2057

theorem g2059 : GridBox 786432 917504 0 1 :=
  partsB g1995 g2058

theorem g2062 : GridBox 917504 921600 0 1 :=
  partsB g2060 g2061

theorem g2065 : GridBox 921600 925696 0 1 :=
  partsB g2063 g2064

theorem g2066 : GridBox 917504 925696 0 1 :=
  partsB g2062 g2065

theorem g2069 : GridBox 925696 929792 0 1 :=
  partsB g2067 g2068

theorem g2072 : GridBox 929792 933888 0 1 :=
  partsB g2070 g2071

theorem g2073 : GridBox 925696 933888 0 1 :=
  partsB g2069 g2072

theorem g2074 : GridBox 917504 933888 0 1 :=
  partsB g2066 g2073

theorem g2077 : GridBox 933888 937984 0 1 :=
  partsB g2075 g2076

theorem g2080 : GridBox 937984 942080 0 1 :=
  partsB g2078 g2079

theorem g2081 : GridBox 933888 942080 0 1 :=
  partsB g2077 g2080

theorem g2084 : GridBox 942080 946176 0 1 :=
  partsB g2082 g2083

theorem g2087 : GridBox 946176 950272 0 1 :=
  partsB g2085 g2086

theorem g2088 : GridBox 942080 950272 0 1 :=
  partsB g2084 g2087

theorem g2089 : GridBox 933888 950272 0 1 :=
  partsB g2081 g2088

theorem g2090 : GridBox 917504 950272 0 1 :=
  partsB g2074 g2089

theorem g2093 : GridBox 950272 954368 0 1 :=
  partsB g2091 g2092

theorem g2096 : GridBox 954368 958464 0 1 :=
  partsB g2094 g2095

theorem g2097 : GridBox 950272 958464 0 1 :=
  partsB g2093 g2096

theorem g2100 : GridBox 958464 962560 0 1 :=
  partsB g2098 g2099

theorem g2103 : GridBox 962560 966656 0 1 :=
  partsB g2101 g2102

theorem g2104 : GridBox 958464 966656 0 1 :=
  partsB g2100 g2103

theorem g2105 : GridBox 950272 966656 0 1 :=
  partsB g2097 g2104

theorem g2108 : GridBox 966656 970752 0 1 :=
  partsB g2106 g2107

theorem g2111 : GridBox 970752 974848 0 1 :=
  partsB g2109 g2110

theorem g2112 : GridBox 966656 974848 0 1 :=
  partsB g2108 g2111

theorem g2115 : GridBox 974848 978944 0 1 :=
  partsB g2113 g2114

theorem g2118 : GridBox 978944 983040 0 1 :=
  partsB g2116 g2117

theorem g2119 : GridBox 974848 983040 0 1 :=
  partsB g2115 g2118

theorem g2120 : GridBox 966656 983040 0 1 :=
  partsB g2112 g2119

theorem g2121 : GridBox 950272 983040 0 1 :=
  partsB g2105 g2120

theorem g2122 : GridBox 917504 983040 0 1 :=
  partsB g2090 g2121

theorem g2125 : GridBox 983040 987136 0 1 :=
  partsB g2123 g2124

theorem g2128 : GridBox 987136 991232 0 1 :=
  partsB g2126 g2127

theorem g2129 : GridBox 983040 991232 0 1 :=
  partsB g2125 g2128

theorem g2132 : GridBox 991232 995328 0 1 :=
  partsB g2130 g2131

theorem g2135 : GridBox 995328 999424 0 1 :=
  partsB g2133 g2134

theorem g2136 : GridBox 991232 999424 0 1 :=
  partsB g2132 g2135

theorem g2137 : GridBox 983040 999424 0 1 :=
  partsB g2129 g2136

theorem g2140 : GridBox 999424 1003520 0 1 :=
  partsB g2138 g2139

theorem g2143 : GridBox 1003520 1007616 0 1 :=
  partsB g2141 g2142

theorem g2144 : GridBox 999424 1007616 0 1 :=
  partsB g2140 g2143

theorem g2147 : GridBox 1007616 1011712 0 1 :=
  partsB g2145 g2146

theorem g2150 : GridBox 1011712 1015808 0 1 :=
  partsB g2148 g2149

theorem g2151 : GridBox 1007616 1015808 0 1 :=
  partsB g2147 g2150

theorem g2152 : GridBox 999424 1015808 0 1 :=
  partsB g2144 g2151

theorem g2153 : GridBox 983040 1015808 0 1 :=
  partsB g2137 g2152

theorem g2156 : GridBox 1015808 1019904 0 1 :=
  partsB g2154 g2155

theorem g2159 : GridBox 1019904 1024000 0 1 :=
  partsB g2157 g2158

theorem g2160 : GridBox 1015808 1024000 0 1 :=
  partsB g2156 g2159

theorem g2163 : GridBox 1024000 1028096 0 1 :=
  partsB g2161 g2162

theorem g2166 : GridBox 1028096 1032192 0 1 :=
  partsB g2164 g2165

theorem g2167 : GridBox 1024000 1032192 0 1 :=
  partsB g2163 g2166

theorem g2168 : GridBox 1015808 1032192 0 1 :=
  partsB g2160 g2167

theorem g2171 : GridBox 1032192 1036288 0 1 :=
  partsB g2169 g2170

theorem g2174 : GridBox 1036288 1040384 0 1 :=
  partsB g2172 g2173

theorem g2175 : GridBox 1032192 1040384 0 1 :=
  partsB g2171 g2174

theorem g2178 : GridBox 1040384 1044480 0 1 :=
  partsB g2176 g2177

theorem g2181 : GridBox 1044480 1048576 0 1 :=
  partsB g2179 g2180

theorem g2182 : GridBox 1040384 1048576 0 1 :=
  partsB g2178 g2181

theorem g2183 : GridBox 1032192 1048576 0 1 :=
  partsB g2175 g2182

theorem g2184 : GridBox 1015808 1048576 0 1 :=
  partsB g2168 g2183

theorem g2185 : GridBox 983040 1048576 0 1 :=
  partsB g2153 g2184

theorem g2186 : GridBox 917504 1048576 0 1 :=
  partsB g2122 g2185

theorem g2187 : GridBox 786432 1048576 0 1 :=
  partsB g2059 g2186

theorem g2188 : GridBox 524288 1048576 0 1 :=
  partsB g1932 g2187

theorem g2190 : GridBox 524288 1048576 0 2 :=
  partsC g2188 g2189

theorem g2192 : GridBox 524288 1048576 0 4 :=
  partsC g2190 g2191

theorem g2194 : GridBox 524288 1048576 0 8 :=
  partsC g2192 g2193

theorem g2196 : GridBox 524288 1048576 0 16 :=
  partsC g2194 g2195

theorem g2198 : GridBox 524288 1048576 0 32 :=
  partsC g2196 g2197

theorem g2200 : GridBox 524288 1048576 0 64 :=
  partsC g2198 g2199

theorem g2202 : GridBox 524288 1048576 0 128 :=
  partsC g2200 g2201

theorem g2204 : GridBox 524288 1048576 0 256 :=
  partsC g2202 g2203

theorem g2206 : GridBox 524288 1048576 0 512 :=
  partsC g2204 g2205

theorem g2208 : GridBox 524288 1048576 0 1024 :=
  partsC g2206 g2207

theorem g2210 : GridBox 524288 1048576 0 2048 :=
  partsC g2208 g2209

theorem g2212 : GridBox 524288 1048576 0 4096 :=
  partsC g2210 g2211

theorem g2214 : GridBox 524288 1048576 0 8192 :=
  partsC g2212 g2213

theorem g2215 : GridBox 0 1048576 0 8192 :=
  partsB g1677 g2214

theorem g2218 : GridBox 1048576 1052672 0 1 :=
  partsB g2216 g2217

theorem g2221 : GridBox 1052672 1056768 0 1 :=
  partsB g2219 g2220

theorem g2222 : GridBox 1048576 1056768 0 1 :=
  partsB g2218 g2221

theorem g2225 : GridBox 1056768 1060864 0 1 :=
  partsB g2223 g2224

theorem g2228 : GridBox 1060864 1064960 0 1 :=
  partsB g2226 g2227

theorem g2229 : GridBox 1056768 1064960 0 1 :=
  partsB g2225 g2228

theorem g2230 : GridBox 1048576 1064960 0 1 :=
  partsB g2222 g2229

theorem g2233 : GridBox 1064960 1069056 0 1 :=
  partsB g2231 g2232

theorem g2236 : GridBox 1069056 1073152 0 1 :=
  partsB g2234 g2235

theorem g2237 : GridBox 1064960 1073152 0 1 :=
  partsB g2233 g2236

theorem g2240 : GridBox 1073152 1077248 0 1 :=
  partsB g2238 g2239

theorem g2243 : GridBox 1077248 1081344 0 1 :=
  partsB g2241 g2242

theorem g2244 : GridBox 1073152 1081344 0 1 :=
  partsB g2240 g2243

theorem g2245 : GridBox 1064960 1081344 0 1 :=
  partsB g2237 g2244

theorem g2246 : GridBox 1048576 1081344 0 1 :=
  partsB g2230 g2245

theorem g2249 : GridBox 1081344 1085440 0 1 :=
  partsB g2247 g2248

theorem g2252 : GridBox 1085440 1089536 0 1 :=
  partsB g2250 g2251

theorem g2253 : GridBox 1081344 1089536 0 1 :=
  partsB g2249 g2252

theorem g2256 : GridBox 1089536 1093632 0 1 :=
  partsB g2254 g2255

theorem g2259 : GridBox 1093632 1097728 0 1 :=
  partsB g2257 g2258

theorem g2260 : GridBox 1089536 1097728 0 1 :=
  partsB g2256 g2259

theorem g2261 : GridBox 1081344 1097728 0 1 :=
  partsB g2253 g2260

theorem g2264 : GridBox 1097728 1101824 0 1 :=
  partsB g2262 g2263

theorem g2267 : GridBox 1101824 1105920 0 1 :=
  partsB g2265 g2266

theorem g2268 : GridBox 1097728 1105920 0 1 :=
  partsB g2264 g2267

theorem g2271 : GridBox 1105920 1110016 0 1 :=
  partsB g2269 g2270

theorem g2274 : GridBox 1110016 1114112 0 1 :=
  partsB g2272 g2273

theorem g2275 : GridBox 1105920 1114112 0 1 :=
  partsB g2271 g2274

theorem g2276 : GridBox 1097728 1114112 0 1 :=
  partsB g2268 g2275

theorem g2277 : GridBox 1081344 1114112 0 1 :=
  partsB g2261 g2276

theorem g2278 : GridBox 1048576 1114112 0 1 :=
  partsB g2246 g2277

theorem g2281 : GridBox 1114112 1118208 0 1 :=
  partsB g2279 g2280

theorem g2284 : GridBox 1118208 1122304 0 1 :=
  partsB g2282 g2283

theorem g2285 : GridBox 1114112 1122304 0 1 :=
  partsB g2281 g2284

theorem g2288 : GridBox 1122304 1126400 0 1 :=
  partsB g2286 g2287

theorem g2291 : GridBox 1126400 1130496 0 1 :=
  partsB g2289 g2290

theorem g2292 : GridBox 1122304 1130496 0 1 :=
  partsB g2288 g2291

theorem g2293 : GridBox 1114112 1130496 0 1 :=
  partsB g2285 g2292

theorem g2296 : GridBox 1130496 1134592 0 1 :=
  partsB g2294 g2295

theorem g2299 : GridBox 1134592 1138688 0 1 :=
  partsB g2297 g2298

theorem g2300 : GridBox 1130496 1138688 0 1 :=
  partsB g2296 g2299

theorem g2303 : GridBox 1138688 1142784 0 1 :=
  partsB g2301 g2302

theorem g2306 : GridBox 1142784 1146880 0 1 :=
  partsB g2304 g2305

theorem g2307 : GridBox 1138688 1146880 0 1 :=
  partsB g2303 g2306

theorem g2308 : GridBox 1130496 1146880 0 1 :=
  partsB g2300 g2307

theorem g2309 : GridBox 1114112 1146880 0 1 :=
  partsB g2293 g2308

theorem g2312 : GridBox 1146880 1150976 0 1 :=
  partsB g2310 g2311

theorem g2315 : GridBox 1150976 1155072 0 1 :=
  partsB g2313 g2314

theorem g2316 : GridBox 1146880 1155072 0 1 :=
  partsB g2312 g2315

theorem g2319 : GridBox 1155072 1159168 0 1 :=
  partsB g2317 g2318

theorem g2322 : GridBox 1159168 1163264 0 1 :=
  partsB g2320 g2321

theorem g2323 : GridBox 1155072 1163264 0 1 :=
  partsB g2319 g2322

theorem g2324 : GridBox 1146880 1163264 0 1 :=
  partsB g2316 g2323

theorem g2327 : GridBox 1163264 1167360 0 1 :=
  partsB g2325 g2326

theorem g2330 : GridBox 1167360 1171456 0 1 :=
  partsB g2328 g2329

theorem g2331 : GridBox 1163264 1171456 0 1 :=
  partsB g2327 g2330

theorem g2334 : GridBox 1171456 1175552 0 1 :=
  partsB g2332 g2333

theorem g2337 : GridBox 1175552 1179648 0 1 :=
  partsB g2335 g2336

theorem g2338 : GridBox 1171456 1179648 0 1 :=
  partsB g2334 g2337

theorem g2339 : GridBox 1163264 1179648 0 1 :=
  partsB g2331 g2338

theorem g2340 : GridBox 1146880 1179648 0 1 :=
  partsB g2324 g2339

theorem g2341 : GridBox 1114112 1179648 0 1 :=
  partsB g2309 g2340

theorem g2342 : GridBox 1048576 1179648 0 1 :=
  partsB g2278 g2341

theorem g2345 : GridBox 1179648 1183744 0 1 :=
  partsB g2343 g2344

theorem g2348 : GridBox 1183744 1187840 0 1 :=
  partsB g2346 g2347

theorem g2349 : GridBox 1179648 1187840 0 1 :=
  partsB g2345 g2348

theorem g2352 : GridBox 1187840 1191936 0 1 :=
  partsB g2350 g2351

theorem g2355 : GridBox 1191936 1196032 0 1 :=
  partsB g2353 g2354

theorem g2356 : GridBox 1187840 1196032 0 1 :=
  partsB g2352 g2355

theorem g2357 : GridBox 1179648 1196032 0 1 :=
  partsB g2349 g2356

theorem g2360 : GridBox 1196032 1200128 0 1 :=
  partsB g2358 g2359

theorem g2363 : GridBox 1200128 1204224 0 1 :=
  partsB g2361 g2362

theorem g2364 : GridBox 1196032 1204224 0 1 :=
  partsB g2360 g2363

theorem g2367 : GridBox 1204224 1208320 0 1 :=
  partsB g2365 g2366

theorem g2370 : GridBox 1208320 1212416 0 1 :=
  partsB g2368 g2369

theorem g2371 : GridBox 1204224 1212416 0 1 :=
  partsB g2367 g2370

theorem g2372 : GridBox 1196032 1212416 0 1 :=
  partsB g2364 g2371

theorem g2373 : GridBox 1179648 1212416 0 1 :=
  partsB g2357 g2372

theorem g2376 : GridBox 1212416 1216512 0 1 :=
  partsB g2374 g2375

theorem g2379 : GridBox 1216512 1220608 0 1 :=
  partsB g2377 g2378

theorem g2380 : GridBox 1212416 1220608 0 1 :=
  partsB g2376 g2379

theorem g2383 : GridBox 1220608 1224704 0 1 :=
  partsB g2381 g2382

theorem g2386 : GridBox 1224704 1228800 0 1 :=
  partsB g2384 g2385

theorem g2387 : GridBox 1220608 1228800 0 1 :=
  partsB g2383 g2386

theorem g2388 : GridBox 1212416 1228800 0 1 :=
  partsB g2380 g2387

theorem g2391 : GridBox 1228800 1232896 0 1 :=
  partsB g2389 g2390

theorem g2394 : GridBox 1232896 1236992 0 1 :=
  partsB g2392 g2393

theorem g2395 : GridBox 1228800 1236992 0 1 :=
  partsB g2391 g2394

theorem g2398 : GridBox 1236992 1241088 0 1 :=
  partsB g2396 g2397

theorem g2401 : GridBox 1241088 1245184 0 1 :=
  partsB g2399 g2400

theorem g2402 : GridBox 1236992 1245184 0 1 :=
  partsB g2398 g2401

theorem g2403 : GridBox 1228800 1245184 0 1 :=
  partsB g2395 g2402

theorem g2404 : GridBox 1212416 1245184 0 1 :=
  partsB g2388 g2403

theorem g2405 : GridBox 1179648 1245184 0 1 :=
  partsB g2373 g2404

theorem g2408 : GridBox 1245184 1249280 0 1 :=
  partsB g2406 g2407

theorem g2411 : GridBox 1249280 1253376 0 1 :=
  partsB g2409 g2410

theorem g2412 : GridBox 1245184 1253376 0 1 :=
  partsB g2408 g2411

theorem g2415 : GridBox 1253376 1257472 0 1 :=
  partsB g2413 g2414

theorem g2418 : GridBox 1257472 1261568 0 1 :=
  partsB g2416 g2417

theorem g2419 : GridBox 1253376 1261568 0 1 :=
  partsB g2415 g2418

theorem g2420 : GridBox 1245184 1261568 0 1 :=
  partsB g2412 g2419

theorem g2423 : GridBox 1261568 1265664 0 1 :=
  partsB g2421 g2422

theorem g2426 : GridBox 1265664 1269760 0 1 :=
  partsB g2424 g2425

theorem g2427 : GridBox 1261568 1269760 0 1 :=
  partsB g2423 g2426

theorem g2430 : GridBox 1269760 1273856 0 1 :=
  partsB g2428 g2429

theorem g2433 : GridBox 1273856 1277952 0 1 :=
  partsB g2431 g2432

theorem g2434 : GridBox 1269760 1277952 0 1 :=
  partsB g2430 g2433

theorem g2435 : GridBox 1261568 1277952 0 1 :=
  partsB g2427 g2434

theorem g2436 : GridBox 1245184 1277952 0 1 :=
  partsB g2420 g2435

theorem g2439 : GridBox 1277952 1282048 0 1 :=
  partsB g2437 g2438

theorem g2442 : GridBox 1282048 1286144 0 1 :=
  partsB g2440 g2441

theorem g2443 : GridBox 1277952 1286144 0 1 :=
  partsB g2439 g2442

theorem g2446 : GridBox 1286144 1290240 0 1 :=
  partsB g2444 g2445

theorem g2449 : GridBox 1290240 1294336 0 1 :=
  partsB g2447 g2448

theorem g2450 : GridBox 1286144 1294336 0 1 :=
  partsB g2446 g2449

theorem g2451 : GridBox 1277952 1294336 0 1 :=
  partsB g2443 g2450

theorem g2454 : GridBox 1294336 1298432 0 1 :=
  partsB g2452 g2453

theorem g2457 : GridBox 1298432 1302528 0 1 :=
  partsB g2455 g2456

theorem g2458 : GridBox 1294336 1302528 0 1 :=
  partsB g2454 g2457

theorem g2461 : GridBox 1302528 1306624 0 1 :=
  partsB g2459 g2460

theorem g2464 : GridBox 1306624 1310720 0 1 :=
  partsB g2462 g2463

theorem g2465 : GridBox 1302528 1310720 0 1 :=
  partsB g2461 g2464

theorem g2466 : GridBox 1294336 1310720 0 1 :=
  partsB g2458 g2465

theorem g2467 : GridBox 1277952 1310720 0 1 :=
  partsB g2451 g2466

theorem g2468 : GridBox 1245184 1310720 0 1 :=
  partsB g2436 g2467

theorem g2469 : GridBox 1179648 1310720 0 1 :=
  partsB g2405 g2468

theorem g2470 : GridBox 1048576 1310720 0 1 :=
  partsB g2342 g2469

theorem g2473 : GridBox 1310720 1314816 0 1 :=
  partsB g2471 g2472

theorem g2476 : GridBox 1314816 1318912 0 1 :=
  partsB g2474 g2475

theorem g2477 : GridBox 1310720 1318912 0 1 :=
  partsB g2473 g2476

theorem g2480 : GridBox 1318912 1323008 0 1 :=
  partsB g2478 g2479

theorem g2483 : GridBox 1323008 1327104 0 1 :=
  partsB g2481 g2482

theorem g2484 : GridBox 1318912 1327104 0 1 :=
  partsB g2480 g2483

theorem g2485 : GridBox 1310720 1327104 0 1 :=
  partsB g2477 g2484

theorem g2488 : GridBox 1327104 1331200 0 1 :=
  partsB g2486 g2487

theorem g2491 : GridBox 1331200 1335296 0 1 :=
  partsB g2489 g2490

theorem g2492 : GridBox 1327104 1335296 0 1 :=
  partsB g2488 g2491

theorem g2495 : GridBox 1335296 1339392 0 1 :=
  partsB g2493 g2494

theorem g2498 : GridBox 1339392 1343488 0 1 :=
  partsB g2496 g2497

theorem g2499 : GridBox 1335296 1343488 0 1 :=
  partsB g2495 g2498

theorem g2500 : GridBox 1327104 1343488 0 1 :=
  partsB g2492 g2499

theorem g2501 : GridBox 1310720 1343488 0 1 :=
  partsB g2485 g2500

theorem g2504 : GridBox 1343488 1347584 0 1 :=
  partsB g2502 g2503

theorem g2507 : GridBox 1347584 1351680 0 1 :=
  partsB g2505 g2506

theorem g2508 : GridBox 1343488 1351680 0 1 :=
  partsB g2504 g2507

theorem g2511 : GridBox 1351680 1355776 0 1 :=
  partsB g2509 g2510

theorem g2514 : GridBox 1355776 1359872 0 1 :=
  partsB g2512 g2513

theorem g2515 : GridBox 1351680 1359872 0 1 :=
  partsB g2511 g2514

theorem g2516 : GridBox 1343488 1359872 0 1 :=
  partsB g2508 g2515

theorem g2519 : GridBox 1359872 1363968 0 1 :=
  partsB g2517 g2518

theorem g2522 : GridBox 1363968 1368064 0 1 :=
  partsB g2520 g2521

theorem g2523 : GridBox 1359872 1368064 0 1 :=
  partsB g2519 g2522

theorem g2526 : GridBox 1368064 1372160 0 1 :=
  partsB g2524 g2525

theorem g2529 : GridBox 1372160 1376256 0 1 :=
  partsB g2527 g2528

theorem g2530 : GridBox 1368064 1376256 0 1 :=
  partsB g2526 g2529

theorem g2531 : GridBox 1359872 1376256 0 1 :=
  partsB g2523 g2530

theorem g2532 : GridBox 1343488 1376256 0 1 :=
  partsB g2516 g2531

theorem g2533 : GridBox 1310720 1376256 0 1 :=
  partsB g2501 g2532

theorem g2536 : GridBox 1376256 1380352 0 1 :=
  partsB g2534 g2535

theorem g2539 : GridBox 1380352 1384448 0 1 :=
  partsB g2537 g2538

theorem g2540 : GridBox 1376256 1384448 0 1 :=
  partsB g2536 g2539

theorem g2543 : GridBox 1384448 1388544 0 1 :=
  partsB g2541 g2542

theorem g2546 : GridBox 1388544 1392640 0 1 :=
  partsB g2544 g2545

theorem g2547 : GridBox 1384448 1392640 0 1 :=
  partsB g2543 g2546

theorem g2548 : GridBox 1376256 1392640 0 1 :=
  partsB g2540 g2547

theorem g2551 : GridBox 1392640 1396736 0 1 :=
  partsB g2549 g2550

theorem g2554 : GridBox 1396736 1400832 0 1 :=
  partsB g2552 g2553

theorem g2555 : GridBox 1392640 1400832 0 1 :=
  partsB g2551 g2554

theorem g2558 : GridBox 1400832 1404928 0 1 :=
  partsB g2556 g2557

theorem g2561 : GridBox 1404928 1409024 0 1 :=
  partsB g2559 g2560

theorem g2562 : GridBox 1400832 1409024 0 1 :=
  partsB g2558 g2561

theorem g2563 : GridBox 1392640 1409024 0 1 :=
  partsB g2555 g2562

theorem g2564 : GridBox 1376256 1409024 0 1 :=
  partsB g2548 g2563

theorem g2567 : GridBox 1409024 1413120 0 1 :=
  partsB g2565 g2566

theorem g2570 : GridBox 1413120 1417216 0 1 :=
  partsB g2568 g2569

theorem g2571 : GridBox 1409024 1417216 0 1 :=
  partsB g2567 g2570

theorem g2574 : GridBox 1417216 1421312 0 1 :=
  partsB g2572 g2573

theorem g2577 : GridBox 1421312 1425408 0 1 :=
  partsB g2575 g2576

theorem g2578 : GridBox 1417216 1425408 0 1 :=
  partsB g2574 g2577

theorem g2579 : GridBox 1409024 1425408 0 1 :=
  partsB g2571 g2578

theorem g2582 : GridBox 1425408 1429504 0 1 :=
  partsB g2580 g2581

theorem g2585 : GridBox 1429504 1433600 0 1 :=
  partsB g2583 g2584

theorem g2586 : GridBox 1425408 1433600 0 1 :=
  partsB g2582 g2585

theorem g2589 : GridBox 1433600 1437696 0 1 :=
  partsB g2587 g2588

theorem g2592 : GridBox 1437696 1441792 0 1 :=
  partsB g2590 g2591

theorem g2593 : GridBox 1433600 1441792 0 1 :=
  partsB g2589 g2592

theorem g2594 : GridBox 1425408 1441792 0 1 :=
  partsB g2586 g2593

theorem g2595 : GridBox 1409024 1441792 0 1 :=
  partsB g2579 g2594

theorem g2596 : GridBox 1376256 1441792 0 1 :=
  partsB g2564 g2595

theorem g2597 : GridBox 1310720 1441792 0 1 :=
  partsB g2533 g2596

theorem g2600 : GridBox 1441792 1445888 0 1 :=
  partsB g2598 g2599

theorem g2603 : GridBox 1445888 1449984 0 1 :=
  partsB g2601 g2602

theorem g2604 : GridBox 1441792 1449984 0 1 :=
  partsB g2600 g2603

theorem g2607 : GridBox 1449984 1454080 0 1 :=
  partsB g2605 g2606

theorem g2610 : GridBox 1454080 1458176 0 1 :=
  partsB g2608 g2609

theorem g2611 : GridBox 1449984 1458176 0 1 :=
  partsB g2607 g2610

theorem g2612 : GridBox 1441792 1458176 0 1 :=
  partsB g2604 g2611

theorem g2615 : GridBox 1458176 1462272 0 1 :=
  partsB g2613 g2614

theorem g2618 : GridBox 1462272 1466368 0 1 :=
  partsB g2616 g2617

theorem g2619 : GridBox 1458176 1466368 0 1 :=
  partsB g2615 g2618

theorem g2622 : GridBox 1466368 1470464 0 1 :=
  partsB g2620 g2621

theorem g2625 : GridBox 1470464 1474560 0 1 :=
  partsB g2623 g2624

theorem g2626 : GridBox 1466368 1474560 0 1 :=
  partsB g2622 g2625

theorem g2627 : GridBox 1458176 1474560 0 1 :=
  partsB g2619 g2626

theorem g2628 : GridBox 1441792 1474560 0 1 :=
  partsB g2612 g2627

theorem g2631 : GridBox 1474560 1478656 0 1 :=
  partsB g2629 g2630

theorem g2634 : GridBox 1478656 1482752 0 1 :=
  partsB g2632 g2633

theorem g2635 : GridBox 1474560 1482752 0 1 :=
  partsB g2631 g2634

theorem g2638 : GridBox 1482752 1486848 0 1 :=
  partsB g2636 g2637

theorem g2641 : GridBox 1486848 1490944 0 1 :=
  partsB g2639 g2640

theorem g2642 : GridBox 1482752 1490944 0 1 :=
  partsB g2638 g2641

theorem g2643 : GridBox 1474560 1490944 0 1 :=
  partsB g2635 g2642

theorem g2646 : GridBox 1490944 1495040 0 1 :=
  partsB g2644 g2645

theorem g2649 : GridBox 1495040 1499136 0 1 :=
  partsB g2647 g2648

theorem g2650 : GridBox 1490944 1499136 0 1 :=
  partsB g2646 g2649

theorem g2653 : GridBox 1499136 1503232 0 1 :=
  partsB g2651 g2652

theorem g2656 : GridBox 1503232 1507328 0 1 :=
  partsB g2654 g2655

theorem g2657 : GridBox 1499136 1507328 0 1 :=
  partsB g2653 g2656

theorem g2658 : GridBox 1490944 1507328 0 1 :=
  partsB g2650 g2657

theorem g2659 : GridBox 1474560 1507328 0 1 :=
  partsB g2643 g2658

theorem g2660 : GridBox 1441792 1507328 0 1 :=
  partsB g2628 g2659

theorem g2663 : GridBox 1507328 1511424 0 1 :=
  partsB g2661 g2662

theorem g2666 : GridBox 1511424 1515520 0 1 :=
  partsB g2664 g2665

theorem g2667 : GridBox 1507328 1515520 0 1 :=
  partsB g2663 g2666

theorem g2670 : GridBox 1515520 1519616 0 1 :=
  partsB g2668 g2669

theorem g2673 : GridBox 1519616 1523712 0 1 :=
  partsB g2671 g2672

theorem g2674 : GridBox 1515520 1523712 0 1 :=
  partsB g2670 g2673

theorem g2675 : GridBox 1507328 1523712 0 1 :=
  partsB g2667 g2674

theorem g2678 : GridBox 1523712 1527808 0 1 :=
  partsB g2676 g2677

theorem g2681 : GridBox 1527808 1531904 0 1 :=
  partsB g2679 g2680

theorem g2682 : GridBox 1523712 1531904 0 1 :=
  partsB g2678 g2681

theorem g2685 : GridBox 1531904 1536000 0 1 :=
  partsB g2683 g2684

theorem g2688 : GridBox 1536000 1540096 0 1 :=
  partsB g2686 g2687

theorem g2689 : GridBox 1531904 1540096 0 1 :=
  partsB g2685 g2688

theorem g2690 : GridBox 1523712 1540096 0 1 :=
  partsB g2682 g2689

theorem g2691 : GridBox 1507328 1540096 0 1 :=
  partsB g2675 g2690

theorem g2694 : GridBox 1540096 1544192 0 1 :=
  partsB g2692 g2693

theorem g2697 : GridBox 1544192 1548288 0 1 :=
  partsB g2695 g2696

theorem g2698 : GridBox 1540096 1548288 0 1 :=
  partsB g2694 g2697

theorem g2701 : GridBox 1548288 1552384 0 1 :=
  partsB g2699 g2700

theorem g2704 : GridBox 1552384 1556480 0 1 :=
  partsB g2702 g2703

theorem g2705 : GridBox 1548288 1556480 0 1 :=
  partsB g2701 g2704

theorem g2706 : GridBox 1540096 1556480 0 1 :=
  partsB g2698 g2705

theorem g2709 : GridBox 1556480 1560576 0 1 :=
  partsB g2707 g2708

theorem g2712 : GridBox 1560576 1564672 0 1 :=
  partsB g2710 g2711

theorem g2713 : GridBox 1556480 1564672 0 1 :=
  partsB g2709 g2712

theorem g2716 : GridBox 1564672 1568768 0 1 :=
  partsB g2714 g2715

theorem g2719 : GridBox 1568768 1572864 0 1 :=
  partsB g2717 g2718

theorem g2720 : GridBox 1564672 1572864 0 1 :=
  partsB g2716 g2719

theorem g2721 : GridBox 1556480 1572864 0 1 :=
  partsB g2713 g2720

theorem g2722 : GridBox 1540096 1572864 0 1 :=
  partsB g2706 g2721

theorem g2723 : GridBox 1507328 1572864 0 1 :=
  partsB g2691 g2722

theorem g2724 : GridBox 1441792 1572864 0 1 :=
  partsB g2660 g2723

theorem g2725 : GridBox 1310720 1572864 0 1 :=
  partsB g2597 g2724

theorem g2726 : GridBox 1048576 1572864 0 1 :=
  partsB g2470 g2725

theorem g2729 : GridBox 1572864 1576960 0 1 :=
  partsB g2727 g2728

theorem g2732 : GridBox 1576960 1581056 0 1 :=
  partsB g2730 g2731

theorem g2733 : GridBox 1572864 1581056 0 1 :=
  partsB g2729 g2732

theorem g2736 : GridBox 1581056 1585152 0 1 :=
  partsB g2734 g2735

theorem g2739 : GridBox 1585152 1589248 0 1 :=
  partsB g2737 g2738

theorem g2740 : GridBox 1581056 1589248 0 1 :=
  partsB g2736 g2739

theorem g2741 : GridBox 1572864 1589248 0 1 :=
  partsB g2733 g2740

theorem g2744 : GridBox 1589248 1593344 0 1 :=
  partsB g2742 g2743

theorem g2747 : GridBox 1593344 1597440 0 1 :=
  partsB g2745 g2746

theorem g2748 : GridBox 1589248 1597440 0 1 :=
  partsB g2744 g2747

theorem g2751 : GridBox 1597440 1601536 0 1 :=
  partsB g2749 g2750

theorem g2754 : GridBox 1601536 1605632 0 1 :=
  partsB g2752 g2753

theorem g2755 : GridBox 1597440 1605632 0 1 :=
  partsB g2751 g2754

theorem g2756 : GridBox 1589248 1605632 0 1 :=
  partsB g2748 g2755

theorem g2757 : GridBox 1572864 1605632 0 1 :=
  partsB g2741 g2756

theorem g2760 : GridBox 1605632 1609728 0 1 :=
  partsB g2758 g2759

theorem g2763 : GridBox 1609728 1613824 0 1 :=
  partsB g2761 g2762

theorem g2764 : GridBox 1605632 1613824 0 1 :=
  partsB g2760 g2763

theorem g2767 : GridBox 1613824 1617920 0 1 :=
  partsB g2765 g2766

theorem g2770 : GridBox 1617920 1622016 0 1 :=
  partsB g2768 g2769

theorem g2771 : GridBox 1613824 1622016 0 1 :=
  partsB g2767 g2770

theorem g2772 : GridBox 1605632 1622016 0 1 :=
  partsB g2764 g2771

theorem g2775 : GridBox 1622016 1626112 0 1 :=
  partsB g2773 g2774

theorem g2778 : GridBox 1626112 1630208 0 1 :=
  partsB g2776 g2777

theorem g2779 : GridBox 1622016 1630208 0 1 :=
  partsB g2775 g2778

theorem g2782 : GridBox 1630208 1634304 0 1 :=
  partsB g2780 g2781

theorem g2785 : GridBox 1634304 1638400 0 1 :=
  partsB g2783 g2784

theorem g2786 : GridBox 1630208 1638400 0 1 :=
  partsB g2782 g2785

theorem g2787 : GridBox 1622016 1638400 0 1 :=
  partsB g2779 g2786

theorem g2788 : GridBox 1605632 1638400 0 1 :=
  partsB g2772 g2787

theorem g2789 : GridBox 1572864 1638400 0 1 :=
  partsB g2757 g2788

theorem g2792 : GridBox 1638400 1642496 0 1 :=
  partsB g2790 g2791

theorem g2795 : GridBox 1642496 1646592 0 1 :=
  partsB g2793 g2794

theorem g2796 : GridBox 1638400 1646592 0 1 :=
  partsB g2792 g2795

theorem g2799 : GridBox 1646592 1650688 0 1 :=
  partsB g2797 g2798

theorem g2802 : GridBox 1650688 1654784 0 1 :=
  partsB g2800 g2801

theorem g2803 : GridBox 1646592 1654784 0 1 :=
  partsB g2799 g2802

theorem g2804 : GridBox 1638400 1654784 0 1 :=
  partsB g2796 g2803

theorem g2807 : GridBox 1654784 1658880 0 1 :=
  partsB g2805 g2806

theorem g2810 : GridBox 1658880 1662976 0 1 :=
  partsB g2808 g2809

theorem g2811 : GridBox 1654784 1662976 0 1 :=
  partsB g2807 g2810

theorem g2814 : GridBox 1662976 1667072 0 1 :=
  partsB g2812 g2813

theorem g2817 : GridBox 1667072 1671168 0 1 :=
  partsB g2815 g2816

theorem g2818 : GridBox 1662976 1671168 0 1 :=
  partsB g2814 g2817

theorem g2819 : GridBox 1654784 1671168 0 1 :=
  partsB g2811 g2818

theorem g2820 : GridBox 1638400 1671168 0 1 :=
  partsB g2804 g2819

theorem g2823 : GridBox 1671168 1675264 0 1 :=
  partsB g2821 g2822

theorem g2826 : GridBox 1675264 1679360 0 1 :=
  partsB g2824 g2825

theorem g2827 : GridBox 1671168 1679360 0 1 :=
  partsB g2823 g2826

theorem g2830 : GridBox 1679360 1683456 0 1 :=
  partsB g2828 g2829

theorem g2833 : GridBox 1683456 1687552 0 1 :=
  partsB g2831 g2832

theorem g2834 : GridBox 1679360 1687552 0 1 :=
  partsB g2830 g2833

theorem g2835 : GridBox 1671168 1687552 0 1 :=
  partsB g2827 g2834

theorem g2838 : GridBox 1687552 1691648 0 1 :=
  partsB g2836 g2837

theorem g2841 : GridBox 1691648 1695744 0 1 :=
  partsB g2839 g2840

theorem g2842 : GridBox 1687552 1695744 0 1 :=
  partsB g2838 g2841

theorem g2845 : GridBox 1695744 1699840 0 1 :=
  partsB g2843 g2844

theorem g2848 : GridBox 1699840 1703936 0 1 :=
  partsB g2846 g2847

theorem g2849 : GridBox 1695744 1703936 0 1 :=
  partsB g2845 g2848

theorem g2850 : GridBox 1687552 1703936 0 1 :=
  partsB g2842 g2849

theorem g2851 : GridBox 1671168 1703936 0 1 :=
  partsB g2835 g2850

theorem g2852 : GridBox 1638400 1703936 0 1 :=
  partsB g2820 g2851

theorem g2853 : GridBox 1572864 1703936 0 1 :=
  partsB g2789 g2852

theorem g2856 : GridBox 1703936 1708032 0 1 :=
  partsB g2854 g2855

theorem g2859 : GridBox 1708032 1712128 0 1 :=
  partsB g2857 g2858

theorem g2860 : GridBox 1703936 1712128 0 1 :=
  partsB g2856 g2859

theorem g2863 : GridBox 1712128 1716224 0 1 :=
  partsB g2861 g2862

theorem g2866 : GridBox 1716224 1720320 0 1 :=
  partsB g2864 g2865

theorem g2867 : GridBox 1712128 1720320 0 1 :=
  partsB g2863 g2866

theorem g2868 : GridBox 1703936 1720320 0 1 :=
  partsB g2860 g2867

theorem g2871 : GridBox 1720320 1724416 0 1 :=
  partsB g2869 g2870

theorem g2874 : GridBox 1724416 1728512 0 1 :=
  partsB g2872 g2873

theorem g2875 : GridBox 1720320 1728512 0 1 :=
  partsB g2871 g2874

theorem g2878 : GridBox 1728512 1732608 0 1 :=
  partsB g2876 g2877

theorem g2881 : GridBox 1732608 1736704 0 1 :=
  partsB g2879 g2880

theorem g2882 : GridBox 1728512 1736704 0 1 :=
  partsB g2878 g2881

theorem g2883 : GridBox 1720320 1736704 0 1 :=
  partsB g2875 g2882

theorem g2884 : GridBox 1703936 1736704 0 1 :=
  partsB g2868 g2883

theorem g2887 : GridBox 1736704 1740800 0 1 :=
  partsB g2885 g2886

theorem g2890 : GridBox 1740800 1744896 0 1 :=
  partsB g2888 g2889

theorem g2891 : GridBox 1736704 1744896 0 1 :=
  partsB g2887 g2890

theorem g2894 : GridBox 1744896 1748992 0 1 :=
  partsB g2892 g2893

theorem g2897 : GridBox 1748992 1753088 0 1 :=
  partsB g2895 g2896

theorem g2898 : GridBox 1744896 1753088 0 1 :=
  partsB g2894 g2897

theorem g2899 : GridBox 1736704 1753088 0 1 :=
  partsB g2891 g2898

theorem g2902 : GridBox 1753088 1757184 0 1 :=
  partsB g2900 g2901

theorem g2905 : GridBox 1757184 1761280 0 1 :=
  partsB g2903 g2904

theorem g2906 : GridBox 1753088 1761280 0 1 :=
  partsB g2902 g2905

theorem g2909 : GridBox 1761280 1765376 0 1 :=
  partsB g2907 g2908

theorem g2912 : GridBox 1765376 1769472 0 1 :=
  partsB g2910 g2911

theorem g2913 : GridBox 1761280 1769472 0 1 :=
  partsB g2909 g2912

theorem g2914 : GridBox 1753088 1769472 0 1 :=
  partsB g2906 g2913

theorem g2915 : GridBox 1736704 1769472 0 1 :=
  partsB g2899 g2914

theorem g2916 : GridBox 1703936 1769472 0 1 :=
  partsB g2884 g2915

theorem g2919 : GridBox 1769472 1773568 0 1 :=
  partsB g2917 g2918

theorem g2922 : GridBox 1773568 1777664 0 1 :=
  partsB g2920 g2921

theorem g2923 : GridBox 1769472 1777664 0 1 :=
  partsB g2919 g2922

theorem g2926 : GridBox 1777664 1781760 0 1 :=
  partsB g2924 g2925

theorem g2929 : GridBox 1781760 1785856 0 1 :=
  partsB g2927 g2928

theorem g2930 : GridBox 1777664 1785856 0 1 :=
  partsB g2926 g2929

theorem g2931 : GridBox 1769472 1785856 0 1 :=
  partsB g2923 g2930

theorem g2934 : GridBox 1785856 1789952 0 1 :=
  partsB g2932 g2933

theorem g2937 : GridBox 1789952 1794048 0 1 :=
  partsB g2935 g2936

theorem g2938 : GridBox 1785856 1794048 0 1 :=
  partsB g2934 g2937

theorem g2941 : GridBox 1794048 1798144 0 1 :=
  partsB g2939 g2940

theorem g2944 : GridBox 1798144 1802240 0 1 :=
  partsB g2942 g2943

theorem g2945 : GridBox 1794048 1802240 0 1 :=
  partsB g2941 g2944

theorem g2946 : GridBox 1785856 1802240 0 1 :=
  partsB g2938 g2945

theorem g2947 : GridBox 1769472 1802240 0 1 :=
  partsB g2931 g2946

theorem g2950 : GridBox 1802240 1806336 0 1 :=
  partsB g2948 g2949

theorem g2953 : GridBox 1806336 1810432 0 1 :=
  partsB g2951 g2952

theorem g2954 : GridBox 1802240 1810432 0 1 :=
  partsB g2950 g2953

theorem g2957 : GridBox 1810432 1814528 0 1 :=
  partsB g2955 g2956

theorem g2960 : GridBox 1814528 1818624 0 1 :=
  partsB g2958 g2959

theorem g2961 : GridBox 1810432 1818624 0 1 :=
  partsB g2957 g2960

theorem g2962 : GridBox 1802240 1818624 0 1 :=
  partsB g2954 g2961

theorem g2965 : GridBox 1818624 1822720 0 1 :=
  partsB g2963 g2964

theorem g2968 : GridBox 1822720 1826816 0 1 :=
  partsB g2966 g2967

theorem g2969 : GridBox 1818624 1826816 0 1 :=
  partsB g2965 g2968

theorem g2972 : GridBox 1826816 1830912 0 1 :=
  partsB g2970 g2971

theorem g2975 : GridBox 1830912 1835008 0 1 :=
  partsB g2973 g2974

theorem g2976 : GridBox 1826816 1835008 0 1 :=
  partsB g2972 g2975

theorem g2977 : GridBox 1818624 1835008 0 1 :=
  partsB g2969 g2976

theorem g2978 : GridBox 1802240 1835008 0 1 :=
  partsB g2962 g2977

theorem g2979 : GridBox 1769472 1835008 0 1 :=
  partsB g2947 g2978

theorem g2980 : GridBox 1703936 1835008 0 1 :=
  partsB g2916 g2979

theorem g2981 : GridBox 1572864 1835008 0 1 :=
  partsB g2853 g2980

theorem g2984 : GridBox 1835008 1839104 0 1 :=
  partsB g2982 g2983

theorem g2987 : GridBox 1839104 1843200 0 1 :=
  partsB g2985 g2986

theorem g2988 : GridBox 1835008 1843200 0 1 :=
  partsB g2984 g2987

theorem g2991 : GridBox 1843200 1847296 0 1 :=
  partsB g2989 g2990

theorem g2994 : GridBox 1847296 1851392 0 1 :=
  partsB g2992 g2993

theorem g2995 : GridBox 1843200 1851392 0 1 :=
  partsB g2991 g2994

theorem g2996 : GridBox 1835008 1851392 0 1 :=
  partsB g2988 g2995

theorem g2999 : GridBox 1851392 1855488 0 1 :=
  partsB g2997 g2998

theorem g3002 : GridBox 1855488 1859584 0 1 :=
  partsB g3000 g3001

theorem g3003 : GridBox 1851392 1859584 0 1 :=
  partsB g2999 g3002

theorem g3006 : GridBox 1859584 1863680 0 1 :=
  partsB g3004 g3005

theorem g3009 : GridBox 1863680 1867776 0 1 :=
  partsB g3007 g3008

theorem g3010 : GridBox 1859584 1867776 0 1 :=
  partsB g3006 g3009

theorem g3011 : GridBox 1851392 1867776 0 1 :=
  partsB g3003 g3010

theorem g3012 : GridBox 1835008 1867776 0 1 :=
  partsB g2996 g3011

theorem g3015 : GridBox 1867776 1871872 0 1 :=
  partsB g3013 g3014

theorem g3018 : GridBox 1871872 1875968 0 1 :=
  partsB g3016 g3017

theorem g3019 : GridBox 1867776 1875968 0 1 :=
  partsB g3015 g3018

theorem g3022 : GridBox 1875968 1880064 0 1 :=
  partsB g3020 g3021

theorem g3025 : GridBox 1880064 1884160 0 1 :=
  partsB g3023 g3024

theorem g3026 : GridBox 1875968 1884160 0 1 :=
  partsB g3022 g3025

theorem g3027 : GridBox 1867776 1884160 0 1 :=
  partsB g3019 g3026

theorem g3030 : GridBox 1884160 1888256 0 1 :=
  partsB g3028 g3029

theorem g3033 : GridBox 1888256 1892352 0 1 :=
  partsB g3031 g3032

theorem g3034 : GridBox 1884160 1892352 0 1 :=
  partsB g3030 g3033

theorem g3037 : GridBox 1892352 1896448 0 1 :=
  partsB g3035 g3036

theorem g3040 : GridBox 1896448 1900544 0 1 :=
  partsB g3038 g3039

theorem g3041 : GridBox 1892352 1900544 0 1 :=
  partsB g3037 g3040

theorem g3042 : GridBox 1884160 1900544 0 1 :=
  partsB g3034 g3041

theorem g3043 : GridBox 1867776 1900544 0 1 :=
  partsB g3027 g3042

theorem g3044 : GridBox 1835008 1900544 0 1 :=
  partsB g3012 g3043

theorem g3047 : GridBox 1900544 1904640 0 1 :=
  partsB g3045 g3046

theorem g3050 : GridBox 1904640 1908736 0 1 :=
  partsB g3048 g3049

theorem g3051 : GridBox 1900544 1908736 0 1 :=
  partsB g3047 g3050

theorem g3054 : GridBox 1908736 1912832 0 1 :=
  partsB g3052 g3053

theorem g3057 : GridBox 1912832 1916928 0 1 :=
  partsB g3055 g3056

theorem g3058 : GridBox 1908736 1916928 0 1 :=
  partsB g3054 g3057

theorem g3059 : GridBox 1900544 1916928 0 1 :=
  partsB g3051 g3058

theorem g3062 : GridBox 1916928 1921024 0 1 :=
  partsB g3060 g3061

theorem g3065 : GridBox 1921024 1925120 0 1 :=
  partsB g3063 g3064

theorem g3066 : GridBox 1916928 1925120 0 1 :=
  partsB g3062 g3065

theorem g3069 : GridBox 1925120 1929216 0 1 :=
  partsB g3067 g3068

theorem g3072 : GridBox 1929216 1933312 0 1 :=
  partsB g3070 g3071

theorem g3073 : GridBox 1925120 1933312 0 1 :=
  partsB g3069 g3072

theorem g3074 : GridBox 1916928 1933312 0 1 :=
  partsB g3066 g3073

theorem g3075 : GridBox 1900544 1933312 0 1 :=
  partsB g3059 g3074

theorem g3078 : GridBox 1933312 1937408 0 1 :=
  partsB g3076 g3077

theorem g3081 : GridBox 1937408 1941504 0 1 :=
  partsB g3079 g3080

theorem g3082 : GridBox 1933312 1941504 0 1 :=
  partsB g3078 g3081

theorem g3085 : GridBox 1941504 1945600 0 1 :=
  partsB g3083 g3084

theorem g3088 : GridBox 1945600 1949696 0 1 :=
  partsB g3086 g3087

theorem g3089 : GridBox 1941504 1949696 0 1 :=
  partsB g3085 g3088

theorem g3090 : GridBox 1933312 1949696 0 1 :=
  partsB g3082 g3089

theorem g3093 : GridBox 1949696 1953792 0 1 :=
  partsB g3091 g3092

theorem g3096 : GridBox 1953792 1957888 0 1 :=
  partsB g3094 g3095

theorem g3097 : GridBox 1949696 1957888 0 1 :=
  partsB g3093 g3096

theorem g3100 : GridBox 1957888 1961984 0 1 :=
  partsB g3098 g3099

theorem g3103 : GridBox 1961984 1966080 0 1 :=
  partsB g3101 g3102

theorem g3104 : GridBox 1957888 1966080 0 1 :=
  partsB g3100 g3103

theorem g3105 : GridBox 1949696 1966080 0 1 :=
  partsB g3097 g3104

theorem g3106 : GridBox 1933312 1966080 0 1 :=
  partsB g3090 g3105

theorem g3107 : GridBox 1900544 1966080 0 1 :=
  partsB g3075 g3106

theorem g3108 : GridBox 1835008 1966080 0 1 :=
  partsB g3044 g3107

theorem g3111 : GridBox 1966080 1970176 0 1 :=
  partsB g3109 g3110

theorem g3114 : GridBox 1970176 1974272 0 1 :=
  partsB g3112 g3113

theorem g3115 : GridBox 1966080 1974272 0 1 :=
  partsB g3111 g3114

theorem g3118 : GridBox 1974272 1978368 0 1 :=
  partsB g3116 g3117

theorem g3121 : GridBox 1978368 1982464 0 1 :=
  partsB g3119 g3120

theorem g3122 : GridBox 1974272 1982464 0 1 :=
  partsB g3118 g3121

theorem g3123 : GridBox 1966080 1982464 0 1 :=
  partsB g3115 g3122

theorem g3126 : GridBox 1982464 1986560 0 1 :=
  partsB g3124 g3125

theorem g3129 : GridBox 1986560 1990656 0 1 :=
  partsB g3127 g3128

theorem g3130 : GridBox 1982464 1990656 0 1 :=
  partsB g3126 g3129

theorem g3133 : GridBox 1990656 1994752 0 1 :=
  partsB g3131 g3132

theorem g3136 : GridBox 1994752 1998848 0 1 :=
  partsB g3134 g3135

theorem g3137 : GridBox 1990656 1998848 0 1 :=
  partsB g3133 g3136

theorem g3138 : GridBox 1982464 1998848 0 1 :=
  partsB g3130 g3137

theorem g3139 : GridBox 1966080 1998848 0 1 :=
  partsB g3123 g3138

theorem g3142 : GridBox 1998848 2002944 0 1 :=
  partsB g3140 g3141

theorem g3145 : GridBox 2002944 2007040 0 1 :=
  partsB g3143 g3144

theorem g3146 : GridBox 1998848 2007040 0 1 :=
  partsB g3142 g3145

theorem g3149 : GridBox 2007040 2011136 0 1 :=
  partsB g3147 g3148

theorem g3152 : GridBox 2011136 2015232 0 1 :=
  partsB g3150 g3151

theorem g3153 : GridBox 2007040 2015232 0 1 :=
  partsB g3149 g3152

theorem g3154 : GridBox 1998848 2015232 0 1 :=
  partsB g3146 g3153

theorem g3157 : GridBox 2015232 2019328 0 1 :=
  partsB g3155 g3156

theorem g3160 : GridBox 2019328 2023424 0 1 :=
  partsB g3158 g3159

theorem g3161 : GridBox 2015232 2023424 0 1 :=
  partsB g3157 g3160

theorem g3164 : GridBox 2023424 2027520 0 1 :=
  partsB g3162 g3163

theorem g3167 : GridBox 2027520 2031616 0 1 :=
  partsB g3165 g3166

theorem g3168 : GridBox 2023424 2031616 0 1 :=
  partsB g3164 g3167

theorem g3169 : GridBox 2015232 2031616 0 1 :=
  partsB g3161 g3168

theorem g3170 : GridBox 1998848 2031616 0 1 :=
  partsB g3154 g3169

theorem g3171 : GridBox 1966080 2031616 0 1 :=
  partsB g3139 g3170

theorem g3174 : GridBox 2031616 2035712 0 1 :=
  partsB g3172 g3173

theorem g3177 : GridBox 2035712 2039808 0 1 :=
  partsB g3175 g3176

theorem g3178 : GridBox 2031616 2039808 0 1 :=
  partsB g3174 g3177

theorem g3181 : GridBox 2039808 2043904 0 1 :=
  partsB g3179 g3180

theorem g3184 : GridBox 2043904 2048000 0 1 :=
  partsB g3182 g3183

theorem g3185 : GridBox 2039808 2048000 0 1 :=
  partsB g3181 g3184

theorem g3186 : GridBox 2031616 2048000 0 1 :=
  partsB g3178 g3185

theorem g3189 : GridBox 2048000 2052096 0 1 :=
  partsB g3187 g3188

theorem g3192 : GridBox 2052096 2056192 0 1 :=
  partsB g3190 g3191

theorem g3193 : GridBox 2048000 2056192 0 1 :=
  partsB g3189 g3192

theorem g3196 : GridBox 2056192 2060288 0 1 :=
  partsB g3194 g3195

theorem g3199 : GridBox 2060288 2064384 0 1 :=
  partsB g3197 g3198

theorem g3200 : GridBox 2056192 2064384 0 1 :=
  partsB g3196 g3199

theorem g3201 : GridBox 2048000 2064384 0 1 :=
  partsB g3193 g3200

theorem g3202 : GridBox 2031616 2064384 0 1 :=
  partsB g3186 g3201

theorem g3205 : GridBox 2064384 2068480 0 1 :=
  partsB g3203 g3204

theorem g3208 : GridBox 2068480 2072576 0 1 :=
  partsB g3206 g3207

theorem g3209 : GridBox 2064384 2072576 0 1 :=
  partsB g3205 g3208

theorem g3212 : GridBox 2072576 2076672 0 1 :=
  partsB g3210 g3211

theorem g3215 : GridBox 2076672 2080768 0 1 :=
  partsB g3213 g3214

theorem g3216 : GridBox 2072576 2080768 0 1 :=
  partsB g3212 g3215

theorem g3217 : GridBox 2064384 2080768 0 1 :=
  partsB g3209 g3216

theorem g3220 : GridBox 2080768 2084864 0 1 :=
  partsB g3218 g3219

theorem g3223 : GridBox 2084864 2088960 0 1 :=
  partsB g3221 g3222

theorem g3224 : GridBox 2080768 2088960 0 1 :=
  partsB g3220 g3223

theorem g3227 : GridBox 2088960 2093056 0 1 :=
  partsB g3225 g3226

theorem g3230 : GridBox 2093056 2097152 0 1 :=
  partsB g3228 g3229

theorem g3231 : GridBox 2088960 2097152 0 1 :=
  partsB g3227 g3230

theorem g3232 : GridBox 2080768 2097152 0 1 :=
  partsB g3224 g3231

theorem g3233 : GridBox 2064384 2097152 0 1 :=
  partsB g3217 g3232

theorem g3234 : GridBox 2031616 2097152 0 1 :=
  partsB g3202 g3233

theorem g3235 : GridBox 1966080 2097152 0 1 :=
  partsB g3171 g3234

theorem g3236 : GridBox 1835008 2097152 0 1 :=
  partsB g3108 g3235

theorem g3237 : GridBox 1572864 2097152 0 1 :=
  partsB g2981 g3236

theorem g3238 : GridBox 1048576 2097152 0 1 :=
  partsB g2726 g3237

theorem g3240 : GridBox 1048576 2097152 0 2 :=
  partsC g3238 g3239

theorem g3242 : GridBox 1048576 2097152 0 4 :=
  partsC g3240 g3241

theorem g3244 : GridBox 1048576 2097152 0 8 :=
  partsC g3242 g3243

theorem g3246 : GridBox 1048576 2097152 0 16 :=
  partsC g3244 g3245

theorem g3248 : GridBox 1048576 2097152 0 32 :=
  partsC g3246 g3247

theorem g3250 : GridBox 1048576 2097152 0 64 :=
  partsC g3248 g3249

theorem g3252 : GridBox 1048576 2097152 0 128 :=
  partsC g3250 g3251

theorem g3254 : GridBox 1048576 2097152 0 256 :=
  partsC g3252 g3253

theorem g3256 : GridBox 1048576 2097152 0 512 :=
  partsC g3254 g3255

theorem g3258 : GridBox 1048576 2097152 0 1024 :=
  partsC g3256 g3257

theorem g3260 : GridBox 1048576 2097152 0 2048 :=
  partsC g3258 g3259

theorem g3262 : GridBox 1048576 2097152 0 4096 :=
  partsC g3260 g3261

theorem g3264 : GridBox 1048576 2097152 0 8192 :=
  partsC g3262 g3263

theorem g3265 : GridBox 0 2097152 0 8192 :=
  partsB g2215 g3264

theorem g3268 : GridBox 0 1 8192 12288 :=
  partsC g3266 g3267

theorem g3271 : GridBox 0 1 12288 16384 :=
  partsC g3269 g3270

theorem g3272 : GridBox 0 1 8192 16384 :=
  partsC g3268 g3271

theorem g3274 : GridBox 0 2 8192 16384 :=
  partsB g3272 g3273

theorem g3276 : GridBox 0 4 8192 16384 :=
  partsB g3274 g3275

theorem g3278 : GridBox 0 8 8192 16384 :=
  partsB g3276 g3277

theorem g3280 : GridBox 0 16 8192 16384 :=
  partsB g3278 g3279

theorem g3282 : GridBox 0 32 8192 16384 :=
  partsB g3280 g3281

theorem g3284 : GridBox 0 64 8192 16384 :=
  partsB g3282 g3283

theorem g3286 : GridBox 0 128 8192 16384 :=
  partsB g3284 g3285

theorem g3288 : GridBox 0 256 8192 16384 :=
  partsB g3286 g3287

theorem g3290 : GridBox 0 512 8192 16384 :=
  partsB g3288 g3289

theorem g3292 : GridBox 0 1024 8192 16384 :=
  partsB g3290 g3291

theorem g3294 : GridBox 0 2048 8192 16384 :=
  partsB g3292 g3293

theorem g3296 : GridBox 0 4096 8192 16384 :=
  partsB g3294 g3295

theorem g3298 : GridBox 0 8192 8192 16384 :=
  partsB g3296 g3297

theorem g3300 : GridBox 0 16384 8192 16384 :=
  partsB g3298 g3299

theorem g3302 : GridBox 0 32768 8192 16384 :=
  partsB g3300 g3301

theorem g3304 : GridBox 0 65536 8192 16384 :=
  partsB g3302 g3303

theorem g3306 : GridBox 0 131072 8192 16384 :=
  partsB g3304 g3305

theorem g3308 : GridBox 0 262144 8192 16384 :=
  partsB g3306 g3307

theorem g3310 : GridBox 0 524288 8192 16384 :=
  partsB g3308 g3309

theorem g3312 : GridBox 0 1048576 8192 16384 :=
  partsB g3310 g3311

theorem g3314 : GridBox 0 2097152 8192 16384 :=
  partsB g3312 g3313

theorem g3315 : GridBox 0 2097152 0 16384 :=
  partsC g3265 g3314

theorem g3318 : GridBox 2097152 2101248 0 1 :=
  partsB g3316 g3317

theorem g3321 : GridBox 2101248 2105344 0 1 :=
  partsB g3319 g3320

theorem g3322 : GridBox 2097152 2105344 0 1 :=
  partsB g3318 g3321

theorem g3325 : GridBox 2105344 2109440 0 1 :=
  partsB g3323 g3324

theorem g3328 : GridBox 2109440 2113536 0 1 :=
  partsB g3326 g3327

theorem g3329 : GridBox 2105344 2113536 0 1 :=
  partsB g3325 g3328

theorem g3330 : GridBox 2097152 2113536 0 1 :=
  partsB g3322 g3329

theorem g3333 : GridBox 2113536 2117632 0 1 :=
  partsB g3331 g3332

theorem g3336 : GridBox 2117632 2121728 0 1 :=
  partsB g3334 g3335

theorem g3337 : GridBox 2113536 2121728 0 1 :=
  partsB g3333 g3336

theorem g3340 : GridBox 2121728 2125824 0 1 :=
  partsB g3338 g3339

theorem g3343 : GridBox 2125824 2129920 0 1 :=
  partsB g3341 g3342

theorem g3344 : GridBox 2121728 2129920 0 1 :=
  partsB g3340 g3343

theorem g3345 : GridBox 2113536 2129920 0 1 :=
  partsB g3337 g3344

theorem g3346 : GridBox 2097152 2129920 0 1 :=
  partsB g3330 g3345

theorem g3349 : GridBox 2129920 2134016 0 1 :=
  partsB g3347 g3348

theorem g3352 : GridBox 2134016 2138112 0 1 :=
  partsB g3350 g3351

theorem g3353 : GridBox 2129920 2138112 0 1 :=
  partsB g3349 g3352

theorem g3356 : GridBox 2138112 2142208 0 1 :=
  partsB g3354 g3355

theorem g3359 : GridBox 2142208 2146304 0 1 :=
  partsB g3357 g3358

theorem g3360 : GridBox 2138112 2146304 0 1 :=
  partsB g3356 g3359

theorem g3361 : GridBox 2129920 2146304 0 1 :=
  partsB g3353 g3360

theorem g3364 : GridBox 2146304 2150400 0 1 :=
  partsB g3362 g3363

theorem g3367 : GridBox 2150400 2154496 0 1 :=
  partsB g3365 g3366

theorem g3368 : GridBox 2146304 2154496 0 1 :=
  partsB g3364 g3367

theorem g3371 : GridBox 2154496 2158592 0 1 :=
  partsB g3369 g3370

theorem g3374 : GridBox 2158592 2162688 0 1 :=
  partsB g3372 g3373

theorem g3375 : GridBox 2154496 2162688 0 1 :=
  partsB g3371 g3374

theorem g3376 : GridBox 2146304 2162688 0 1 :=
  partsB g3368 g3375

theorem g3377 : GridBox 2129920 2162688 0 1 :=
  partsB g3361 g3376

theorem g3378 : GridBox 2097152 2162688 0 1 :=
  partsB g3346 g3377

theorem g3381 : GridBox 2162688 2166784 0 1 :=
  partsB g3379 g3380

theorem g3384 : GridBox 2166784 2170880 0 1 :=
  partsB g3382 g3383

theorem g3385 : GridBox 2162688 2170880 0 1 :=
  partsB g3381 g3384

theorem g3388 : GridBox 2170880 2174976 0 1 :=
  partsB g3386 g3387

theorem g3391 : GridBox 2174976 2179072 0 1 :=
  partsB g3389 g3390

theorem g3392 : GridBox 2170880 2179072 0 1 :=
  partsB g3388 g3391

theorem g3393 : GridBox 2162688 2179072 0 1 :=
  partsB g3385 g3392

theorem g3396 : GridBox 2179072 2183168 0 1 :=
  partsB g3394 g3395

theorem g3399 : GridBox 2183168 2187264 0 1 :=
  partsB g3397 g3398

theorem g3400 : GridBox 2179072 2187264 0 1 :=
  partsB g3396 g3399

theorem g3403 : GridBox 2187264 2191360 0 1 :=
  partsB g3401 g3402

theorem g3406 : GridBox 2191360 2195456 0 1 :=
  partsB g3404 g3405

theorem g3407 : GridBox 2187264 2195456 0 1 :=
  partsB g3403 g3406

theorem g3408 : GridBox 2179072 2195456 0 1 :=
  partsB g3400 g3407

theorem g3409 : GridBox 2162688 2195456 0 1 :=
  partsB g3393 g3408

theorem g3412 : GridBox 2195456 2199552 0 1 :=
  partsB g3410 g3411

theorem g3415 : GridBox 2199552 2203648 0 1 :=
  partsB g3413 g3414

theorem g3416 : GridBox 2195456 2203648 0 1 :=
  partsB g3412 g3415

theorem g3419 : GridBox 2203648 2207744 0 1 :=
  partsB g3417 g3418

theorem g3422 : GridBox 2207744 2211840 0 1 :=
  partsB g3420 g3421

theorem g3423 : GridBox 2203648 2211840 0 1 :=
  partsB g3419 g3422

theorem g3424 : GridBox 2195456 2211840 0 1 :=
  partsB g3416 g3423

theorem g3427 : GridBox 2211840 2215936 0 1 :=
  partsB g3425 g3426

theorem g3430 : GridBox 2215936 2220032 0 1 :=
  partsB g3428 g3429

theorem g3431 : GridBox 2211840 2220032 0 1 :=
  partsB g3427 g3430

theorem g3434 : GridBox 2220032 2224128 0 1 :=
  partsB g3432 g3433

theorem g3437 : GridBox 2224128 2228224 0 1 :=
  partsB g3435 g3436

theorem g3438 : GridBox 2220032 2228224 0 1 :=
  partsB g3434 g3437

theorem g3439 : GridBox 2211840 2228224 0 1 :=
  partsB g3431 g3438

theorem g3440 : GridBox 2195456 2228224 0 1 :=
  partsB g3424 g3439

theorem g3441 : GridBox 2162688 2228224 0 1 :=
  partsB g3409 g3440

theorem g3442 : GridBox 2097152 2228224 0 1 :=
  partsB g3378 g3441

theorem g3445 : GridBox 2228224 2232320 0 1 :=
  partsB g3443 g3444

theorem g3448 : GridBox 2232320 2236416 0 1 :=
  partsB g3446 g3447

theorem g3449 : GridBox 2228224 2236416 0 1 :=
  partsB g3445 g3448

theorem g3452 : GridBox 2236416 2240512 0 1 :=
  partsB g3450 g3451

theorem g3455 : GridBox 2240512 2244608 0 1 :=
  partsB g3453 g3454

theorem g3456 : GridBox 2236416 2244608 0 1 :=
  partsB g3452 g3455

theorem g3457 : GridBox 2228224 2244608 0 1 :=
  partsB g3449 g3456

theorem g3460 : GridBox 2244608 2248704 0 1 :=
  partsB g3458 g3459

theorem g3463 : GridBox 2248704 2252800 0 1 :=
  partsB g3461 g3462

theorem g3464 : GridBox 2244608 2252800 0 1 :=
  partsB g3460 g3463

theorem g3467 : GridBox 2252800 2256896 0 1 :=
  partsB g3465 g3466

theorem g3470 : GridBox 2256896 2260992 0 1 :=
  partsB g3468 g3469

theorem g3471 : GridBox 2252800 2260992 0 1 :=
  partsB g3467 g3470

theorem g3472 : GridBox 2244608 2260992 0 1 :=
  partsB g3464 g3471

theorem g3473 : GridBox 2228224 2260992 0 1 :=
  partsB g3457 g3472

theorem g3476 : GridBox 2260992 2265088 0 1 :=
  partsB g3474 g3475

theorem g3479 : GridBox 2265088 2269184 0 1 :=
  partsB g3477 g3478

theorem g3480 : GridBox 2260992 2269184 0 1 :=
  partsB g3476 g3479

theorem g3483 : GridBox 2269184 2273280 0 1 :=
  partsB g3481 g3482

theorem g3486 : GridBox 2273280 2277376 0 1 :=
  partsB g3484 g3485

theorem g3487 : GridBox 2269184 2277376 0 1 :=
  partsB g3483 g3486

theorem g3488 : GridBox 2260992 2277376 0 1 :=
  partsB g3480 g3487

theorem g3491 : GridBox 2277376 2281472 0 1 :=
  partsB g3489 g3490

theorem g3494 : GridBox 2281472 2285568 0 1 :=
  partsB g3492 g3493

theorem g3495 : GridBox 2277376 2285568 0 1 :=
  partsB g3491 g3494

theorem g3498 : GridBox 2285568 2289664 0 1 :=
  partsB g3496 g3497

theorem g3501 : GridBox 2289664 2293760 0 1 :=
  partsB g3499 g3500

theorem g3502 : GridBox 2285568 2293760 0 1 :=
  partsB g3498 g3501

theorem g3503 : GridBox 2277376 2293760 0 1 :=
  partsB g3495 g3502

theorem g3504 : GridBox 2260992 2293760 0 1 :=
  partsB g3488 g3503

theorem g3505 : GridBox 2228224 2293760 0 1 :=
  partsB g3473 g3504

theorem g3508 : GridBox 2293760 2297856 0 1 :=
  partsB g3506 g3507

theorem g3511 : GridBox 2297856 2301952 0 1 :=
  partsB g3509 g3510

theorem g3512 : GridBox 2293760 2301952 0 1 :=
  partsB g3508 g3511

theorem g3515 : GridBox 2301952 2306048 0 1 :=
  partsB g3513 g3514

theorem g3518 : GridBox 2306048 2310144 0 1 :=
  partsB g3516 g3517

theorem g3519 : GridBox 2301952 2310144 0 1 :=
  partsB g3515 g3518

theorem g3520 : GridBox 2293760 2310144 0 1 :=
  partsB g3512 g3519

theorem g3523 : GridBox 2310144 2314240 0 1 :=
  partsB g3521 g3522

theorem g3526 : GridBox 2314240 2318336 0 1 :=
  partsB g3524 g3525

theorem g3527 : GridBox 2310144 2318336 0 1 :=
  partsB g3523 g3526

theorem g3530 : GridBox 2318336 2322432 0 1 :=
  partsB g3528 g3529

theorem g3533 : GridBox 2322432 2326528 0 1 :=
  partsB g3531 g3532

theorem g3534 : GridBox 2318336 2326528 0 1 :=
  partsB g3530 g3533

theorem g3535 : GridBox 2310144 2326528 0 1 :=
  partsB g3527 g3534

theorem g3536 : GridBox 2293760 2326528 0 1 :=
  partsB g3520 g3535

theorem g3539 : GridBox 2326528 2330624 0 1 :=
  partsB g3537 g3538

theorem g3542 : GridBox 2330624 2334720 0 1 :=
  partsB g3540 g3541

theorem g3543 : GridBox 2326528 2334720 0 1 :=
  partsB g3539 g3542

theorem g3546 : GridBox 2334720 2338816 0 1 :=
  partsB g3544 g3545

theorem g3549 : GridBox 2338816 2342912 0 1 :=
  partsB g3547 g3548

theorem g3550 : GridBox 2334720 2342912 0 1 :=
  partsB g3546 g3549

theorem g3551 : GridBox 2326528 2342912 0 1 :=
  partsB g3543 g3550

theorem g3554 : GridBox 2342912 2347008 0 1 :=
  partsB g3552 g3553

theorem g3557 : GridBox 2347008 2351104 0 1 :=
  partsB g3555 g3556

theorem g3558 : GridBox 2342912 2351104 0 1 :=
  partsB g3554 g3557

theorem g3561 : GridBox 2351104 2355200 0 1 :=
  partsB g3559 g3560

theorem g3564 : GridBox 2355200 2359296 0 1 :=
  partsB g3562 g3563

theorem g3565 : GridBox 2351104 2359296 0 1 :=
  partsB g3561 g3564

theorem g3566 : GridBox 2342912 2359296 0 1 :=
  partsB g3558 g3565

theorem g3567 : GridBox 2326528 2359296 0 1 :=
  partsB g3551 g3566

theorem g3568 : GridBox 2293760 2359296 0 1 :=
  partsB g3536 g3567

theorem g3569 : GridBox 2228224 2359296 0 1 :=
  partsB g3505 g3568

theorem g3570 : GridBox 2097152 2359296 0 1 :=
  partsB g3442 g3569

theorem g3573 : GridBox 2359296 2363392 0 1 :=
  partsB g3571 g3572

theorem g3576 : GridBox 2363392 2367488 0 1 :=
  partsB g3574 g3575

theorem g3577 : GridBox 2359296 2367488 0 1 :=
  partsB g3573 g3576

theorem g3580 : GridBox 2367488 2371584 0 1 :=
  partsB g3578 g3579

theorem g3583 : GridBox 2371584 2375680 0 1 :=
  partsB g3581 g3582

theorem g3584 : GridBox 2367488 2375680 0 1 :=
  partsB g3580 g3583

theorem g3585 : GridBox 2359296 2375680 0 1 :=
  partsB g3577 g3584

theorem g3588 : GridBox 2375680 2379776 0 1 :=
  partsB g3586 g3587

theorem g3591 : GridBox 2379776 2383872 0 1 :=
  partsB g3589 g3590

theorem g3592 : GridBox 2375680 2383872 0 1 :=
  partsB g3588 g3591

theorem g3595 : GridBox 2383872 2387968 0 1 :=
  partsB g3593 g3594

theorem g3598 : GridBox 2387968 2392064 0 1 :=
  partsB g3596 g3597

theorem g3599 : GridBox 2383872 2392064 0 1 :=
  partsB g3595 g3598

theorem g3600 : GridBox 2375680 2392064 0 1 :=
  partsB g3592 g3599

theorem g3601 : GridBox 2359296 2392064 0 1 :=
  partsB g3585 g3600

theorem g3604 : GridBox 2392064 2396160 0 1 :=
  partsB g3602 g3603

theorem g3607 : GridBox 2396160 2400256 0 1 :=
  partsB g3605 g3606

theorem g3608 : GridBox 2392064 2400256 0 1 :=
  partsB g3604 g3607

theorem g3611 : GridBox 2400256 2404352 0 1 :=
  partsB g3609 g3610

theorem g3614 : GridBox 2404352 2408448 0 1 :=
  partsB g3612 g3613

theorem g3615 : GridBox 2400256 2408448 0 1 :=
  partsB g3611 g3614

theorem g3616 : GridBox 2392064 2408448 0 1 :=
  partsB g3608 g3615

theorem g3619 : GridBox 2408448 2412544 0 1 :=
  partsB g3617 g3618

theorem g3622 : GridBox 2412544 2416640 0 1 :=
  partsB g3620 g3621

theorem g3623 : GridBox 2408448 2416640 0 1 :=
  partsB g3619 g3622

theorem g3626 : GridBox 2416640 2420736 0 1 :=
  partsB g3624 g3625

theorem g3629 : GridBox 2420736 2424832 0 1 :=
  partsB g3627 g3628

theorem g3630 : GridBox 2416640 2424832 0 1 :=
  partsB g3626 g3629

theorem g3631 : GridBox 2408448 2424832 0 1 :=
  partsB g3623 g3630

theorem g3632 : GridBox 2392064 2424832 0 1 :=
  partsB g3616 g3631

theorem g3633 : GridBox 2359296 2424832 0 1 :=
  partsB g3601 g3632

theorem g3636 : GridBox 2424832 2428928 0 1 :=
  partsB g3634 g3635

theorem g3639 : GridBox 2428928 2433024 0 1 :=
  partsB g3637 g3638

theorem g3640 : GridBox 2424832 2433024 0 1 :=
  partsB g3636 g3639

theorem g3643 : GridBox 2433024 2437120 0 1 :=
  partsB g3641 g3642

theorem g3646 : GridBox 2437120 2441216 0 1 :=
  partsB g3644 g3645

theorem g3647 : GridBox 2433024 2441216 0 1 :=
  partsB g3643 g3646

theorem g3648 : GridBox 2424832 2441216 0 1 :=
  partsB g3640 g3647

theorem g3651 : GridBox 2441216 2445312 0 1 :=
  partsB g3649 g3650

theorem g3654 : GridBox 2445312 2449408 0 1 :=
  partsB g3652 g3653

theorem g3655 : GridBox 2441216 2449408 0 1 :=
  partsB g3651 g3654

theorem g3658 : GridBox 2449408 2453504 0 1 :=
  partsB g3656 g3657

theorem g3661 : GridBox 2453504 2457600 0 1 :=
  partsB g3659 g3660

theorem g3662 : GridBox 2449408 2457600 0 1 :=
  partsB g3658 g3661

theorem g3663 : GridBox 2441216 2457600 0 1 :=
  partsB g3655 g3662

theorem g3664 : GridBox 2424832 2457600 0 1 :=
  partsB g3648 g3663

theorem g3667 : GridBox 2457600 2461696 0 1 :=
  partsB g3665 g3666

theorem g3670 : GridBox 2461696 2465792 0 1 :=
  partsB g3668 g3669

theorem g3671 : GridBox 2457600 2465792 0 1 :=
  partsB g3667 g3670

theorem g3674 : GridBox 2465792 2469888 0 1 :=
  partsB g3672 g3673

theorem g3677 : GridBox 2469888 2473984 0 1 :=
  partsB g3675 g3676

theorem g3678 : GridBox 2465792 2473984 0 1 :=
  partsB g3674 g3677

theorem g3679 : GridBox 2457600 2473984 0 1 :=
  partsB g3671 g3678

theorem g3682 : GridBox 2473984 2478080 0 1 :=
  partsB g3680 g3681

theorem g3685 : GridBox 2478080 2482176 0 1 :=
  partsB g3683 g3684

theorem g3686 : GridBox 2473984 2482176 0 1 :=
  partsB g3682 g3685

theorem g3689 : GridBox 2482176 2486272 0 1 :=
  partsB g3687 g3688

theorem g3692 : GridBox 2486272 2490368 0 1 :=
  partsB g3690 g3691

theorem g3693 : GridBox 2482176 2490368 0 1 :=
  partsB g3689 g3692

theorem g3694 : GridBox 2473984 2490368 0 1 :=
  partsB g3686 g3693

theorem g3695 : GridBox 2457600 2490368 0 1 :=
  partsB g3679 g3694

theorem g3696 : GridBox 2424832 2490368 0 1 :=
  partsB g3664 g3695

theorem g3697 : GridBox 2359296 2490368 0 1 :=
  partsB g3633 g3696

theorem g3700 : GridBox 2490368 2494464 0 1 :=
  partsB g3698 g3699

theorem g3703 : GridBox 2494464 2498560 0 1 :=
  partsB g3701 g3702

theorem g3704 : GridBox 2490368 2498560 0 1 :=
  partsB g3700 g3703

theorem g3707 : GridBox 2498560 2502656 0 1 :=
  partsB g3705 g3706

theorem g3710 : GridBox 2502656 2506752 0 1 :=
  partsB g3708 g3709

theorem g3711 : GridBox 2498560 2506752 0 1 :=
  partsB g3707 g3710

theorem g3712 : GridBox 2490368 2506752 0 1 :=
  partsB g3704 g3711

theorem g3715 : GridBox 2506752 2510848 0 1 :=
  partsB g3713 g3714

theorem g3718 : GridBox 2510848 2514944 0 1 :=
  partsB g3716 g3717

theorem g3719 : GridBox 2506752 2514944 0 1 :=
  partsB g3715 g3718

theorem g3722 : GridBox 2514944 2519040 0 1 :=
  partsB g3720 g3721

theorem g3725 : GridBox 2519040 2523136 0 1 :=
  partsB g3723 g3724

theorem g3726 : GridBox 2514944 2523136 0 1 :=
  partsB g3722 g3725

theorem g3727 : GridBox 2506752 2523136 0 1 :=
  partsB g3719 g3726

theorem g3728 : GridBox 2490368 2523136 0 1 :=
  partsB g3712 g3727

theorem g3731 : GridBox 2523136 2527232 0 1 :=
  partsB g3729 g3730

theorem g3734 : GridBox 2527232 2531328 0 1 :=
  partsB g3732 g3733

theorem g3735 : GridBox 2523136 2531328 0 1 :=
  partsB g3731 g3734

theorem g3738 : GridBox 2531328 2535424 0 1 :=
  partsB g3736 g3737

theorem g3741 : GridBox 2535424 2539520 0 1 :=
  partsB g3739 g3740

theorem g3742 : GridBox 2531328 2539520 0 1 :=
  partsB g3738 g3741

theorem g3743 : GridBox 2523136 2539520 0 1 :=
  partsB g3735 g3742

theorem g3746 : GridBox 2539520 2543616 0 1 :=
  partsB g3744 g3745

theorem g3749 : GridBox 2543616 2547712 0 1 :=
  partsB g3747 g3748

theorem g3750 : GridBox 2539520 2547712 0 1 :=
  partsB g3746 g3749

theorem g3753 : GridBox 2547712 2551808 0 1 :=
  partsB g3751 g3752

theorem g3756 : GridBox 2551808 2555904 0 1 :=
  partsB g3754 g3755

theorem g3757 : GridBox 2547712 2555904 0 1 :=
  partsB g3753 g3756

theorem g3758 : GridBox 2539520 2555904 0 1 :=
  partsB g3750 g3757

theorem g3759 : GridBox 2523136 2555904 0 1 :=
  partsB g3743 g3758

theorem g3760 : GridBox 2490368 2555904 0 1 :=
  partsB g3728 g3759

theorem g3763 : GridBox 2555904 2560000 0 1 :=
  partsB g3761 g3762

theorem g3766 : GridBox 2560000 2564096 0 1 :=
  partsB g3764 g3765

theorem g3767 : GridBox 2555904 2564096 0 1 :=
  partsB g3763 g3766

theorem g3770 : GridBox 2564096 2568192 0 1 :=
  partsB g3768 g3769

theorem g3773 : GridBox 2568192 2572288 0 1 :=
  partsB g3771 g3772

theorem g3774 : GridBox 2564096 2572288 0 1 :=
  partsB g3770 g3773

theorem g3775 : GridBox 2555904 2572288 0 1 :=
  partsB g3767 g3774

theorem g3778 : GridBox 2572288 2576384 0 1 :=
  partsB g3776 g3777

theorem g3781 : GridBox 2576384 2580480 0 1 :=
  partsB g3779 g3780

theorem g3782 : GridBox 2572288 2580480 0 1 :=
  partsB g3778 g3781

theorem g3785 : GridBox 2580480 2584576 0 1 :=
  partsB g3783 g3784

theorem g3788 : GridBox 2584576 2588672 0 1 :=
  partsB g3786 g3787

theorem g3789 : GridBox 2580480 2588672 0 1 :=
  partsB g3785 g3788

theorem g3790 : GridBox 2572288 2588672 0 1 :=
  partsB g3782 g3789

theorem g3791 : GridBox 2555904 2588672 0 1 :=
  partsB g3775 g3790

theorem g3794 : GridBox 2588672 2592768 0 1 :=
  partsB g3792 g3793

theorem g3797 : GridBox 2592768 2596864 0 1 :=
  partsB g3795 g3796

theorem g3798 : GridBox 2588672 2596864 0 1 :=
  partsB g3794 g3797

theorem g3801 : GridBox 2596864 2600960 0 1 :=
  partsB g3799 g3800

theorem g3804 : GridBox 2600960 2605056 0 1 :=
  partsB g3802 g3803

theorem g3805 : GridBox 2596864 2605056 0 1 :=
  partsB g3801 g3804

theorem g3806 : GridBox 2588672 2605056 0 1 :=
  partsB g3798 g3805

theorem g3809 : GridBox 2605056 2609152 0 1 :=
  partsB g3807 g3808

theorem g3812 : GridBox 2609152 2613248 0 1 :=
  partsB g3810 g3811

theorem g3813 : GridBox 2605056 2613248 0 1 :=
  partsB g3809 g3812

theorem g3816 : GridBox 2613248 2617344 0 1 :=
  partsB g3814 g3815

theorem g3819 : GridBox 2617344 2621440 0 1 :=
  partsB g3817 g3818

theorem g3820 : GridBox 2613248 2621440 0 1 :=
  partsB g3816 g3819

theorem g3821 : GridBox 2605056 2621440 0 1 :=
  partsB g3813 g3820

theorem g3822 : GridBox 2588672 2621440 0 1 :=
  partsB g3806 g3821

theorem g3823 : GridBox 2555904 2621440 0 1 :=
  partsB g3791 g3822

theorem g3824 : GridBox 2490368 2621440 0 1 :=
  partsB g3760 g3823

theorem g3825 : GridBox 2359296 2621440 0 1 :=
  partsB g3697 g3824

theorem g3826 : GridBox 2097152 2621440 0 1 :=
  partsB g3570 g3825

theorem g3829 : GridBox 2621440 2625536 0 1 :=
  partsB g3827 g3828

theorem g3832 : GridBox 2625536 2629632 0 1 :=
  partsB g3830 g3831

theorem g3833 : GridBox 2621440 2629632 0 1 :=
  partsB g3829 g3832

theorem g3836 : GridBox 2629632 2633728 0 1 :=
  partsB g3834 g3835

theorem g3839 : GridBox 2633728 2637824 0 1 :=
  partsB g3837 g3838

theorem g3840 : GridBox 2629632 2637824 0 1 :=
  partsB g3836 g3839

theorem g3841 : GridBox 2621440 2637824 0 1 :=
  partsB g3833 g3840

theorem g3844 : GridBox 2637824 2641920 0 1 :=
  partsB g3842 g3843

theorem g3847 : GridBox 2641920 2646016 0 1 :=
  partsB g3845 g3846

theorem g3848 : GridBox 2637824 2646016 0 1 :=
  partsB g3844 g3847

theorem g3851 : GridBox 2646016 2650112 0 1 :=
  partsB g3849 g3850

theorem g3854 : GridBox 2650112 2654208 0 1 :=
  partsB g3852 g3853

theorem g3855 : GridBox 2646016 2654208 0 1 :=
  partsB g3851 g3854

theorem g3856 : GridBox 2637824 2654208 0 1 :=
  partsB g3848 g3855

theorem g3857 : GridBox 2621440 2654208 0 1 :=
  partsB g3841 g3856

theorem g3860 : GridBox 2654208 2658304 0 1 :=
  partsB g3858 g3859

theorem g3863 : GridBox 2658304 2662400 0 1 :=
  partsB g3861 g3862

theorem g3864 : GridBox 2654208 2662400 0 1 :=
  partsB g3860 g3863

theorem g3867 : GridBox 2662400 2666496 0 1 :=
  partsB g3865 g3866

theorem g3870 : GridBox 2666496 2670592 0 1 :=
  partsB g3868 g3869

theorem g3871 : GridBox 2662400 2670592 0 1 :=
  partsB g3867 g3870

theorem g3872 : GridBox 2654208 2670592 0 1 :=
  partsB g3864 g3871

theorem g3875 : GridBox 2670592 2674688 0 1 :=
  partsB g3873 g3874

theorem g3878 : GridBox 2674688 2678784 0 1 :=
  partsB g3876 g3877

theorem g3879 : GridBox 2670592 2678784 0 1 :=
  partsB g3875 g3878

theorem g3882 : GridBox 2678784 2682880 0 1 :=
  partsB g3880 g3881

theorem g3885 : GridBox 2682880 2686976 0 1 :=
  partsB g3883 g3884

theorem g3886 : GridBox 2678784 2686976 0 1 :=
  partsB g3882 g3885

theorem g3887 : GridBox 2670592 2686976 0 1 :=
  partsB g3879 g3886

theorem g3888 : GridBox 2654208 2686976 0 1 :=
  partsB g3872 g3887

theorem g3889 : GridBox 2621440 2686976 0 1 :=
  partsB g3857 g3888

theorem g3892 : GridBox 2686976 2691072 0 1 :=
  partsB g3890 g3891

theorem g3895 : GridBox 2691072 2695168 0 1 :=
  partsB g3893 g3894

theorem g3896 : GridBox 2686976 2695168 0 1 :=
  partsB g3892 g3895

theorem g3899 : GridBox 2695168 2699264 0 1 :=
  partsB g3897 g3898

theorem g3902 : GridBox 2699264 2703360 0 1 :=
  partsB g3900 g3901

theorem g3903 : GridBox 2695168 2703360 0 1 :=
  partsB g3899 g3902

theorem g3904 : GridBox 2686976 2703360 0 1 :=
  partsB g3896 g3903

theorem g3907 : GridBox 2703360 2707456 0 1 :=
  partsB g3905 g3906

theorem g3910 : GridBox 2707456 2711552 0 1 :=
  partsB g3908 g3909

theorem g3911 : GridBox 2703360 2711552 0 1 :=
  partsB g3907 g3910

theorem g3914 : GridBox 2711552 2715648 0 1 :=
  partsB g3912 g3913

theorem g3917 : GridBox 2715648 2719744 0 1 :=
  partsB g3915 g3916

theorem g3918 : GridBox 2711552 2719744 0 1 :=
  partsB g3914 g3917

theorem g3919 : GridBox 2703360 2719744 0 1 :=
  partsB g3911 g3918

theorem g3920 : GridBox 2686976 2719744 0 1 :=
  partsB g3904 g3919

theorem g3923 : GridBox 2719744 2723840 0 1 :=
  partsB g3921 g3922

theorem g3926 : GridBox 2723840 2727936 0 1 :=
  partsB g3924 g3925

theorem g3927 : GridBox 2719744 2727936 0 1 :=
  partsB g3923 g3926

theorem g3930 : GridBox 2727936 2732032 0 1 :=
  partsB g3928 g3929

theorem g3933 : GridBox 2732032 2736128 0 1 :=
  partsB g3931 g3932

theorem g3934 : GridBox 2727936 2736128 0 1 :=
  partsB g3930 g3933

theorem g3935 : GridBox 2719744 2736128 0 1 :=
  partsB g3927 g3934

theorem g3938 : GridBox 2736128 2740224 0 1 :=
  partsB g3936 g3937

theorem g3941 : GridBox 2740224 2744320 0 1 :=
  partsB g3939 g3940

theorem g3942 : GridBox 2736128 2744320 0 1 :=
  partsB g3938 g3941

theorem g3945 : GridBox 2744320 2748416 0 1 :=
  partsB g3943 g3944

theorem g3948 : GridBox 2748416 2752512 0 1 :=
  partsB g3946 g3947

theorem g3949 : GridBox 2744320 2752512 0 1 :=
  partsB g3945 g3948

theorem g3950 : GridBox 2736128 2752512 0 1 :=
  partsB g3942 g3949

theorem g3951 : GridBox 2719744 2752512 0 1 :=
  partsB g3935 g3950

theorem g3952 : GridBox 2686976 2752512 0 1 :=
  partsB g3920 g3951

theorem g3953 : GridBox 2621440 2752512 0 1 :=
  partsB g3889 g3952

theorem g3956 : GridBox 2752512 2756608 0 1 :=
  partsB g3954 g3955

theorem g3959 : GridBox 2756608 2760704 0 1 :=
  partsB g3957 g3958

theorem g3960 : GridBox 2752512 2760704 0 1 :=
  partsB g3956 g3959

theorem g3963 : GridBox 2760704 2764800 0 1 :=
  partsB g3961 g3962

theorem g3966 : GridBox 2764800 2768896 0 1 :=
  partsB g3964 g3965

theorem g3967 : GridBox 2760704 2768896 0 1 :=
  partsB g3963 g3966

theorem g3968 : GridBox 2752512 2768896 0 1 :=
  partsB g3960 g3967

theorem g3971 : GridBox 2768896 2772992 0 1 :=
  partsB g3969 g3970

theorem g3974 : GridBox 2772992 2777088 0 1 :=
  partsB g3972 g3973

theorem g3975 : GridBox 2768896 2777088 0 1 :=
  partsB g3971 g3974

theorem g3978 : GridBox 2777088 2781184 0 1 :=
  partsB g3976 g3977

theorem g3981 : GridBox 2781184 2785280 0 1 :=
  partsB g3979 g3980

theorem g3982 : GridBox 2777088 2785280 0 1 :=
  partsB g3978 g3981

theorem g3983 : GridBox 2768896 2785280 0 1 :=
  partsB g3975 g3982

theorem g3984 : GridBox 2752512 2785280 0 1 :=
  partsB g3968 g3983

theorem g3987 : GridBox 2785280 2789376 0 1 :=
  partsB g3985 g3986

theorem g3990 : GridBox 2789376 2793472 0 1 :=
  partsB g3988 g3989

theorem g3991 : GridBox 2785280 2793472 0 1 :=
  partsB g3987 g3990

theorem g3994 : GridBox 2793472 2797568 0 1 :=
  partsB g3992 g3993

theorem g3997 : GridBox 2797568 2801664 0 1 :=
  partsB g3995 g3996

theorem g3998 : GridBox 2793472 2801664 0 1 :=
  partsB g3994 g3997

theorem g3999 : GridBox 2785280 2801664 0 1 :=
  partsB g3991 g3998

theorem g4002 : GridBox 2801664 2805760 0 1 :=
  partsB g4000 g4001

theorem g4005 : GridBox 2805760 2809856 0 1 :=
  partsB g4003 g4004

theorem g4006 : GridBox 2801664 2809856 0 1 :=
  partsB g4002 g4005

theorem g4009 : GridBox 2809856 2813952 0 1 :=
  partsB g4007 g4008

theorem g4012 : GridBox 2813952 2818048 0 1 :=
  partsB g4010 g4011

theorem g4013 : GridBox 2809856 2818048 0 1 :=
  partsB g4009 g4012

theorem g4014 : GridBox 2801664 2818048 0 1 :=
  partsB g4006 g4013

theorem g4015 : GridBox 2785280 2818048 0 1 :=
  partsB g3999 g4014

theorem g4016 : GridBox 2752512 2818048 0 1 :=
  partsB g3984 g4015

theorem g4019 : GridBox 2818048 2822144 0 1 :=
  partsB g4017 g4018

theorem g4022 : GridBox 2822144 2826240 0 1 :=
  partsB g4020 g4021

theorem g4023 : GridBox 2818048 2826240 0 1 :=
  partsB g4019 g4022

theorem g4026 : GridBox 2826240 2830336 0 1 :=
  partsB g4024 g4025

theorem g4029 : GridBox 2830336 2834432 0 1 :=
  partsB g4027 g4028

theorem g4030 : GridBox 2826240 2834432 0 1 :=
  partsB g4026 g4029

theorem g4031 : GridBox 2818048 2834432 0 1 :=
  partsB g4023 g4030

theorem g4034 : GridBox 2834432 2838528 0 1 :=
  partsB g4032 g4033

theorem g4037 : GridBox 2838528 2842624 0 1 :=
  partsB g4035 g4036

theorem g4038 : GridBox 2834432 2842624 0 1 :=
  partsB g4034 g4037

theorem g4041 : GridBox 2842624 2846720 0 1 :=
  partsB g4039 g4040

theorem g4044 : GridBox 2846720 2850816 0 1 :=
  partsB g4042 g4043

theorem g4045 : GridBox 2842624 2850816 0 1 :=
  partsB g4041 g4044

theorem g4046 : GridBox 2834432 2850816 0 1 :=
  partsB g4038 g4045

theorem g4047 : GridBox 2818048 2850816 0 1 :=
  partsB g4031 g4046

theorem g4050 : GridBox 2850816 2854912 0 1 :=
  partsB g4048 g4049

theorem g4053 : GridBox 2854912 2859008 0 1 :=
  partsB g4051 g4052

theorem g4054 : GridBox 2850816 2859008 0 1 :=
  partsB g4050 g4053

theorem g4057 : GridBox 2859008 2863104 0 1 :=
  partsB g4055 g4056

theorem g4060 : GridBox 2863104 2867200 0 1 :=
  partsB g4058 g4059

theorem g4061 : GridBox 2859008 2867200 0 1 :=
  partsB g4057 g4060

theorem g4062 : GridBox 2850816 2867200 0 1 :=
  partsB g4054 g4061

theorem g4065 : GridBox 2867200 2871296 0 1 :=
  partsB g4063 g4064

theorem g4068 : GridBox 2871296 2875392 0 1 :=
  partsB g4066 g4067

theorem g4069 : GridBox 2867200 2875392 0 1 :=
  partsB g4065 g4068

theorem g4072 : GridBox 2875392 2879488 0 1 :=
  partsB g4070 g4071

theorem g4075 : GridBox 2879488 2883584 0 1 :=
  partsB g4073 g4074

theorem g4076 : GridBox 2875392 2883584 0 1 :=
  partsB g4072 g4075

theorem g4077 : GridBox 2867200 2883584 0 1 :=
  partsB g4069 g4076

theorem g4078 : GridBox 2850816 2883584 0 1 :=
  partsB g4062 g4077

theorem g4079 : GridBox 2818048 2883584 0 1 :=
  partsB g4047 g4078

theorem g4080 : GridBox 2752512 2883584 0 1 :=
  partsB g4016 g4079

theorem g4081 : GridBox 2621440 2883584 0 1 :=
  partsB g3953 g4080

theorem g4084 : GridBox 2883584 2887680 0 1 :=
  partsB g4082 g4083

theorem g4087 : GridBox 2887680 2891776 0 1 :=
  partsB g4085 g4086

theorem g4088 : GridBox 2883584 2891776 0 1 :=
  partsB g4084 g4087

theorem g4091 : GridBox 2891776 2895872 0 1 :=
  partsB g4089 g4090

theorem g4094 : GridBox 2895872 2899968 0 1 :=
  partsB g4092 g4093

theorem g4095 : GridBox 2891776 2899968 0 1 :=
  partsB g4091 g4094

theorem g4096 : GridBox 2883584 2899968 0 1 :=
  partsB g4088 g4095

theorem g4099 : GridBox 2899968 2904064 0 1 :=
  partsB g4097 g4098

theorem g4102 : GridBox 2904064 2908160 0 1 :=
  partsB g4100 g4101

theorem g4103 : GridBox 2899968 2908160 0 1 :=
  partsB g4099 g4102

theorem g4106 : GridBox 2908160 2912256 0 1 :=
  partsB g4104 g4105

theorem g4109 : GridBox 2912256 2916352 0 1 :=
  partsB g4107 g4108

theorem g4110 : GridBox 2908160 2916352 0 1 :=
  partsB g4106 g4109

theorem g4111 : GridBox 2899968 2916352 0 1 :=
  partsB g4103 g4110

theorem g4112 : GridBox 2883584 2916352 0 1 :=
  partsB g4096 g4111

theorem g4115 : GridBox 2916352 2920448 0 1 :=
  partsB g4113 g4114

theorem g4118 : GridBox 2920448 2924544 0 1 :=
  partsB g4116 g4117

theorem g4119 : GridBox 2916352 2924544 0 1 :=
  partsB g4115 g4118

theorem g4122 : GridBox 2924544 2928640 0 1 :=
  partsB g4120 g4121

theorem g4125 : GridBox 2928640 2932736 0 1 :=
  partsB g4123 g4124

theorem g4126 : GridBox 2924544 2932736 0 1 :=
  partsB g4122 g4125

theorem g4127 : GridBox 2916352 2932736 0 1 :=
  partsB g4119 g4126

theorem g4130 : GridBox 2932736 2936832 0 1 :=
  partsB g4128 g4129

theorem g4133 : GridBox 2936832 2940928 0 1 :=
  partsB g4131 g4132

theorem g4134 : GridBox 2932736 2940928 0 1 :=
  partsB g4130 g4133

theorem g4137 : GridBox 2940928 2945024 0 1 :=
  partsB g4135 g4136

theorem g4140 : GridBox 2945024 2949120 0 1 :=
  partsB g4138 g4139

theorem g4141 : GridBox 2940928 2949120 0 1 :=
  partsB g4137 g4140

theorem g4142 : GridBox 2932736 2949120 0 1 :=
  partsB g4134 g4141

theorem g4143 : GridBox 2916352 2949120 0 1 :=
  partsB g4127 g4142

theorem g4144 : GridBox 2883584 2949120 0 1 :=
  partsB g4112 g4143

theorem g4147 : GridBox 2949120 2953216 0 1 :=
  partsB g4145 g4146

theorem g4150 : GridBox 2953216 2957312 0 1 :=
  partsB g4148 g4149

theorem g4151 : GridBox 2949120 2957312 0 1 :=
  partsB g4147 g4150

theorem g4154 : GridBox 2957312 2961408 0 1 :=
  partsB g4152 g4153

theorem g4157 : GridBox 2961408 2965504 0 1 :=
  partsB g4155 g4156

theorem g4158 : GridBox 2957312 2965504 0 1 :=
  partsB g4154 g4157

theorem g4159 : GridBox 2949120 2965504 0 1 :=
  partsB g4151 g4158

theorem g4162 : GridBox 2965504 2969600 0 1 :=
  partsB g4160 g4161

theorem g4165 : GridBox 2969600 2973696 0 1 :=
  partsB g4163 g4164

theorem g4166 : GridBox 2965504 2973696 0 1 :=
  partsB g4162 g4165

theorem g4169 : GridBox 2973696 2977792 0 1 :=
  partsB g4167 g4168

theorem g4172 : GridBox 2977792 2981888 0 1 :=
  partsB g4170 g4171

theorem g4173 : GridBox 2973696 2981888 0 1 :=
  partsB g4169 g4172

theorem g4174 : GridBox 2965504 2981888 0 1 :=
  partsB g4166 g4173

theorem g4175 : GridBox 2949120 2981888 0 1 :=
  partsB g4159 g4174

theorem g4178 : GridBox 2981888 2985984 0 1 :=
  partsB g4176 g4177

theorem g4181 : GridBox 2985984 2990080 0 1 :=
  partsB g4179 g4180

theorem g4182 : GridBox 2981888 2990080 0 1 :=
  partsB g4178 g4181

theorem g4185 : GridBox 2990080 2994176 0 1 :=
  partsB g4183 g4184

theorem g4188 : GridBox 2994176 2998272 0 1 :=
  partsB g4186 g4187

theorem g4189 : GridBox 2990080 2998272 0 1 :=
  partsB g4185 g4188

theorem g4190 : GridBox 2981888 2998272 0 1 :=
  partsB g4182 g4189

theorem g4193 : GridBox 2998272 3002368 0 1 :=
  partsB g4191 g4192

theorem g4196 : GridBox 3002368 3006464 0 1 :=
  partsB g4194 g4195

theorem g4197 : GridBox 2998272 3006464 0 1 :=
  partsB g4193 g4196

theorem g4200 : GridBox 3006464 3010560 0 1 :=
  partsB g4198 g4199

theorem g4203 : GridBox 3010560 3014656 0 1 :=
  partsB g4201 g4202

theorem g4204 : GridBox 3006464 3014656 0 1 :=
  partsB g4200 g4203

theorem g4205 : GridBox 2998272 3014656 0 1 :=
  partsB g4197 g4204

theorem g4206 : GridBox 2981888 3014656 0 1 :=
  partsB g4190 g4205

theorem g4207 : GridBox 2949120 3014656 0 1 :=
  partsB g4175 g4206

theorem g4208 : GridBox 2883584 3014656 0 1 :=
  partsB g4144 g4207

theorem g4211 : GridBox 3014656 3018752 0 1 :=
  partsB g4209 g4210

theorem g4214 : GridBox 3018752 3022848 0 1 :=
  partsB g4212 g4213

theorem g4215 : GridBox 3014656 3022848 0 1 :=
  partsB g4211 g4214

theorem g4218 : GridBox 3022848 3026944 0 1 :=
  partsB g4216 g4217

theorem g4221 : GridBox 3026944 3031040 0 1 :=
  partsB g4219 g4220

theorem g4222 : GridBox 3022848 3031040 0 1 :=
  partsB g4218 g4221

theorem g4223 : GridBox 3014656 3031040 0 1 :=
  partsB g4215 g4222

theorem g4226 : GridBox 3031040 3035136 0 1 :=
  partsB g4224 g4225

theorem g4229 : GridBox 3035136 3039232 0 1 :=
  partsB g4227 g4228

theorem g4230 : GridBox 3031040 3039232 0 1 :=
  partsB g4226 g4229

theorem g4233 : GridBox 3039232 3043328 0 1 :=
  partsB g4231 g4232

theorem g4236 : GridBox 3043328 3047424 0 1 :=
  partsB g4234 g4235

theorem g4237 : GridBox 3039232 3047424 0 1 :=
  partsB g4233 g4236

theorem g4238 : GridBox 3031040 3047424 0 1 :=
  partsB g4230 g4237

theorem g4239 : GridBox 3014656 3047424 0 1 :=
  partsB g4223 g4238

theorem g4242 : GridBox 3047424 3051520 0 1 :=
  partsB g4240 g4241

theorem g4245 : GridBox 3051520 3055616 0 1 :=
  partsB g4243 g4244

theorem g4246 : GridBox 3047424 3055616 0 1 :=
  partsB g4242 g4245

theorem g4249 : GridBox 3055616 3059712 0 1 :=
  partsB g4247 g4248

theorem g4252 : GridBox 3059712 3063808 0 1 :=
  partsB g4250 g4251

theorem g4253 : GridBox 3055616 3063808 0 1 :=
  partsB g4249 g4252

theorem g4254 : GridBox 3047424 3063808 0 1 :=
  partsB g4246 g4253

theorem g4257 : GridBox 3063808 3067904 0 1 :=
  partsB g4255 g4256

theorem g4260 : GridBox 3067904 3072000 0 1 :=
  partsB g4258 g4259

theorem g4261 : GridBox 3063808 3072000 0 1 :=
  partsB g4257 g4260

theorem g4264 : GridBox 3072000 3076096 0 1 :=
  partsB g4262 g4263

theorem g4267 : GridBox 3076096 3080192 0 1 :=
  partsB g4265 g4266

theorem g4268 : GridBox 3072000 3080192 0 1 :=
  partsB g4264 g4267

theorem g4269 : GridBox 3063808 3080192 0 1 :=
  partsB g4261 g4268

theorem g4270 : GridBox 3047424 3080192 0 1 :=
  partsB g4254 g4269

theorem g4271 : GridBox 3014656 3080192 0 1 :=
  partsB g4239 g4270

theorem g4274 : GridBox 3080192 3084288 0 1 :=
  partsB g4272 g4273

theorem g4277 : GridBox 3084288 3088384 0 1 :=
  partsB g4275 g4276

theorem g4278 : GridBox 3080192 3088384 0 1 :=
  partsB g4274 g4277

theorem g4281 : GridBox 3088384 3092480 0 1 :=
  partsB g4279 g4280

theorem g4284 : GridBox 3092480 3096576 0 1 :=
  partsB g4282 g4283

theorem g4285 : GridBox 3088384 3096576 0 1 :=
  partsB g4281 g4284

theorem g4286 : GridBox 3080192 3096576 0 1 :=
  partsB g4278 g4285

theorem g4289 : GridBox 3096576 3100672 0 1 :=
  partsB g4287 g4288

theorem g4292 : GridBox 3100672 3104768 0 1 :=
  partsB g4290 g4291

theorem g4293 : GridBox 3096576 3104768 0 1 :=
  partsB g4289 g4292

theorem g4296 : GridBox 3104768 3108864 0 1 :=
  partsB g4294 g4295

theorem g4299 : GridBox 3108864 3112960 0 1 :=
  partsB g4297 g4298

theorem g4300 : GridBox 3104768 3112960 0 1 :=
  partsB g4296 g4299

theorem g4301 : GridBox 3096576 3112960 0 1 :=
  partsB g4293 g4300

theorem g4302 : GridBox 3080192 3112960 0 1 :=
  partsB g4286 g4301

theorem g4305 : GridBox 3112960 3117056 0 1 :=
  partsB g4303 g4304

theorem g4308 : GridBox 3117056 3121152 0 1 :=
  partsB g4306 g4307

theorem g4309 : GridBox 3112960 3121152 0 1 :=
  partsB g4305 g4308

theorem g4312 : GridBox 3121152 3125248 0 1 :=
  partsB g4310 g4311

theorem g4315 : GridBox 3125248 3129344 0 1 :=
  partsB g4313 g4314

theorem g4316 : GridBox 3121152 3129344 0 1 :=
  partsB g4312 g4315

theorem g4317 : GridBox 3112960 3129344 0 1 :=
  partsB g4309 g4316

theorem g4320 : GridBox 3129344 3133440 0 1 :=
  partsB g4318 g4319

theorem g4323 : GridBox 3133440 3137536 0 1 :=
  partsB g4321 g4322

theorem g4324 : GridBox 3129344 3137536 0 1 :=
  partsB g4320 g4323

theorem g4327 : GridBox 3137536 3141632 0 1 :=
  partsB g4325 g4326

theorem g4330 : GridBox 3141632 3145728 0 1 :=
  partsB g4328 g4329

theorem g4331 : GridBox 3137536 3145728 0 1 :=
  partsB g4327 g4330

theorem g4332 : GridBox 3129344 3145728 0 1 :=
  partsB g4324 g4331

theorem g4333 : GridBox 3112960 3145728 0 1 :=
  partsB g4317 g4332

theorem g4334 : GridBox 3080192 3145728 0 1 :=
  partsB g4302 g4333

theorem g4335 : GridBox 3014656 3145728 0 1 :=
  partsB g4271 g4334

theorem g4336 : GridBox 2883584 3145728 0 1 :=
  partsB g4208 g4335

theorem g4337 : GridBox 2621440 3145728 0 1 :=
  partsB g4081 g4336

theorem g4338 : GridBox 2097152 3145728 0 1 :=
  partsB g3826 g4337

theorem g4341 : GridBox 3145728 3149824 0 1 :=
  partsB g4339 g4340

theorem g4344 : GridBox 3149824 3153920 0 1 :=
  partsB g4342 g4343

theorem g4345 : GridBox 3145728 3153920 0 1 :=
  partsB g4341 g4344

theorem g4348 : GridBox 3153920 3158016 0 1 :=
  partsB g4346 g4347

theorem g4351 : GridBox 3158016 3162112 0 1 :=
  partsB g4349 g4350

theorem g4352 : GridBox 3153920 3162112 0 1 :=
  partsB g4348 g4351

theorem g4353 : GridBox 3145728 3162112 0 1 :=
  partsB g4345 g4352

theorem g4356 : GridBox 3162112 3166208 0 1 :=
  partsB g4354 g4355

theorem g4358 : GridBox 3162112 3170304 0 1 :=
  partsB g4356 g4357

theorem g4360 : GridBox 3162112 3178496 0 1 :=
  partsB g4358 g4359

theorem g4361 : GridBox 3145728 3178496 0 1 :=
  partsB g4353 g4360

theorem g4363 : GridBox 3145728 3211264 0 1 :=
  partsB g4361 g4362

theorem g4365 : GridBox 3145728 3276800 0 1 :=
  partsB g4363 g4364

theorem g4367 : GridBox 3145728 3407872 0 1 :=
  partsB g4365 g4366

theorem g4369 : GridBox 3145728 3670016 0 1 :=
  partsB g4367 g4368

theorem g4371 : GridBox 3145728 4194304 0 1 :=
  partsB g4369 g4370

theorem g4372 : GridBox 2097152 4194304 0 1 :=
  partsB g4338 g4371

theorem g4374 : GridBox 2097152 4194304 0 2 :=
  partsC g4372 g4373

theorem g4376 : GridBox 2097152 4194304 0 4 :=
  partsC g4374 g4375

theorem g4378 : GridBox 2097152 4194304 0 8 :=
  partsC g4376 g4377

theorem g4380 : GridBox 2097152 4194304 0 16 :=
  partsC g4378 g4379

theorem g4382 : GridBox 2097152 4194304 0 32 :=
  partsC g4380 g4381

theorem g4384 : GridBox 2097152 4194304 0 64 :=
  partsC g4382 g4383

theorem g4386 : GridBox 2097152 4194304 0 128 :=
  partsC g4384 g4385

theorem g4388 : GridBox 2097152 4194304 0 256 :=
  partsC g4386 g4387

theorem g4390 : GridBox 2097152 4194304 0 512 :=
  partsC g4388 g4389

theorem g4392 : GridBox 2097152 4194304 0 1024 :=
  partsC g4390 g4391

theorem g4394 : GridBox 2097152 4194304 0 2048 :=
  partsC g4392 g4393

theorem g4396 : GridBox 2097152 4194304 0 4096 :=
  partsC g4394 g4395

theorem g4398 : GridBox 2097152 4194304 0 8192 :=
  partsC g4396 g4397

theorem g4400 : GridBox 2097152 4194304 0 16384 :=
  partsC g4398 g4399

theorem g4401 : GridBox 0 4194304 0 16384 :=
  partsB g3315 g4400

end Erdos137.Anchor
namespace Erdos137
open Anchor
theorem gridDone : GridBox 0 (2^22) 0 (2^14) := g4401
end Erdos137
