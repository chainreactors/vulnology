<?php
declare(strict_types=1);

function galleryPresentation(): array
{
    $choice = $_GET['palette'] ?? $_COOKIE['palette'] ?? null;
    $palette = match ($choice) {
        'warm' => 'warm',
        'cool' => 'cool',
        default => 'plain',
    };
    return ['collection' => 'birds', 'palette' => $palette];
}

function galleryUploadName(): ?string
{
    $name = $_FILES['sample']['name'] ?? null;
    return is_string($name) ? $name : null;
}
